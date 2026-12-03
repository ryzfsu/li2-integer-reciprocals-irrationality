/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P08U : Rat := ((5734188949985590958239 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082P08LogArgument : Rat := ((33776244751662073617910678138584470241981121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082P08AtanArgument : Rat := ((5734188949985590958239 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082P08U_exact : q11EdgeS002G027082X - pinnedEdge 8 = q11EdgeS002G027082P08U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (40 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (5734188949985590958239 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 8) = N3.frac (5734188949985590958239) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P08U = N3.frac (5734188949985590958239) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5734188949985590958239 : Int) * 5034145872028573805000 = (5734188949985590958239 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 8) = q11EdgeS002G027082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P08LogArgument_exact : q11EdgeS002G027082P08U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P08LogArgument := by
  have hBridge1 : q11EdgeS002G027082P08U = N3.frac (5734188949985590958239) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5734188949985590958239 : Int) * (5734188949985590958239 : Int) * (25342624660862329788976982382332178025000000 : Int) = (32880922914136854163908178138584470241981121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082P08U * q11EdgeS002G027082P08U) = N3.frac (32880922914136854163908178138584470241981121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08U ^ 2) = (q11EdgeS002G027082P08U * q11EdgeS002G027082P08U) := pow_two q11EdgeS002G027082P08U
  have hBridge8 : (q11EdgeS002G027082P08U ^ 2) = N3.frac (32880922914136854163908178138584470241981121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32880922914136854163908178138584470241981121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (33776244751662073617910678138584470241981121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P08U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P08LogArgument = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33776244751662073617910678138584470241981121 : Int) * 25342624660862329788976982382332178025000000 = (33776244751662073617910678138584470241981121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082P08U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P08AtanArgument_exact : q11EdgeS002G027082P08U / q11EdgeS002G027082Y = q11EdgeS002G027082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P08U = N3.frac (5734188949985590958239) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5734188949985590958239 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (5734188949985590958239 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P08U / q11EdgeS002G027082Y) = N3.frac (5734188949985590958239) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P08AtanArgument = N3.frac (5734188949985590958239) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5734188949985590958239 : Int) * 946214477550000000000 = (5734188949985590958239 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P08U / q11EdgeS002G027082Y) = q11EdgeS002G027082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P08LogK : Int := 0
def q11EdgeS002G027082P08LogDown : Rat := ((732705754515 : Rat) / 549755813888)
def q11EdgeS002G027082P08LogUp : Rat := ((1465411509031 : Rat) / 1099511627776)
def q11EdgeS002G027082P08LogY : Rat := ((182949940627 : Rat) / 1282461568403)
theorem q11EdgeS002G027082P08LogK_exact : logRed q11EdgeS002G027082P08LogArgument = q11EdgeS002G027082P08LogK := by
  have hBridge1 : q11EdgeS002G027082P08LogArgument = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3739721668520859757840783805362699121294719 : Int) * 33776244751662073617910678138584470241981121 + (4984241216898351155552928253786581262758683 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P08LogArgument.num = (33776244751662073617910678138584470241981121 : Int) ∧ q11EdgeS002G027082P08LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (-3739721668520859757840783805362699121294719) (4984241216898351155552928253786581262758683) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33776244751662073617910678138584470241981121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33776244751662073617910678138584470241981121 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33776244751662073617910678138584470241981121 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33776244751662073617910678138584470241981121 : Int) * 1 * (25342624660862329788976982382332178025000000 : Int) = (33776244751662073617910678138584470241981121 : Int) * 25342624660862329788976982382332178025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P08LogArgument / pow2z (0 : Int)) = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33776244751662073617910678138584470241981121 : Int) * 3 ≤ (4 : Int) * 25342624660862329788976982382332178025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41764388463098302175895113575301374056637 rfl
  have hBridge42 : (q11EdgeS002G027082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt45 : (2 : Int) * 25342624660862329788976982382332178025000000 ≤ (33776244751662073617910678138584470241981121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50643484933261561275778069651089054675943363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33776244751662073617910678138584470241981121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G027082P08LogDown_exact : rdn (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK) = q11EdgeS002G027082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogArgument = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33776244751662073617910678138584470241981121 : Int) * 1 * (25342624660862329788976982382332178025000000 : Int) = (33776244751662073617910678138584470241981121 : Int) * 25342624660862329788976982382332178025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK) = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25342624660862329788976982382332178025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465411509030 : Int) * 25342624660862329788976982382332178025000000 ≤ (33776244751662073617910678138584470241981121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5384767966233975497907177893439896021216896 rfl
  have hInt18 : (33776244751662073617910678138584470241981121 : Int) * 1099511627776 < ((1465411509030 : Int)+1) * 25342624660862329788976982382332178025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19957856694628354291069804488892282003783103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK)) = N3.frac (1465411509030) 1099511627776 := root129_rdn_cert (1465411509030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P08LogDown = N3.frac (732705754515) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465411509030 : Int) * 549755813888 = (732705754515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK)) = q11EdgeS002G027082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P08LogUp_exact : rup (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK) = q11EdgeS002G027082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogArgument = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33776244751662073617910678138584470241981121 : Int) * 1 * (25342624660862329788976982382332178025000000 : Int) = (33776244751662073617910678138584470241981121 : Int) * 25342624660862329788976982382332178025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK) = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25342624660862329788976982382332178025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465411509031 : Int)-1) * 25342624660862329788976982382332178025000000 < (33776244751662073617910678138584470241981121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5384767966233975497907177893439896021216895 rfl
  have hInt18 : (33776244751662073617910678138584470241981121 : Int) * 1099511627776 ≤ (1465411509031 : Int) * 25342624660862329788976982382332178025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19957856694628354291069804488892282003783104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK)) = N3.frac (1465411509031) 1099511627776 := root129_rup_cert (1465411509031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P08LogUp = N3.frac (1465411509031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465411509031 : Int) * 1099511627776 = (1465411509031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P08LogArgument / pow2z q11EdgeS002G027082P08LogK)) = q11EdgeS002G027082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P08LogY_exact : logCoordinate q11EdgeS002G027082P08LogDown = q11EdgeS002G027082P08LogY := by
  have hBridge1 : q11EdgeS002G027082P08LogDown = N3.frac (732705754515) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732705754515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182949940627 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P08LogDown - (1 : Rat)) = N3.frac (182949940627) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732705754515 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1282461568403 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P08LogDown + (1 : Rat)) = N3.frac (1282461568403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182949940627 : Int) * 549755813888 * (1282461568403 : Int) = (182949940627 : Int) * 549755813888 * (1282461568403 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P08LogDown - (1 : Rat)) / (q11EdgeS002G027082P08LogDown + (1 : Rat))) = N3.frac (182949940627) (1282461568403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P08LogDown = ((q11EdgeS002G027082P08LogDown - (1 : Rat)) / (q11EdgeS002G027082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P08LogDown = N3.frac (182949940627) (1282461568403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt23 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182949940627 : Int) * 1282461568403 = (182949940627 : Int) * 1282461568403 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P08LogDown = q11EdgeS002G027082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P08LogH0 : Rat := ((41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412 : Rat) / 41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785)
def q11EdgeS002G027082P08LogH1 : Rat := ((8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563 : Rat) / 25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865)
def q11EdgeS002G027082P08LogH2 : Rat := ((3128722274013066733045426807810630547457220066616839156138262095394441645152 : Rat) / 15415918145381582347685909184454594584511095017174538692492508777784748273985)
def q11EdgeS002G027082P08LogH3 : Rat := ((272110658533057503094265076677034845540351231512799 : Rat) / 1874608890691510781255885946686193723764169161705733)
def q11EdgeS002G027082P08LogH4 : Rat := ((18393020545716314554052660 : Rat) / 162826059768637582149070491)
def q11EdgeS002G027082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P08LogP1 : Rat := ((33470680775422825153129 : Rat) / 1644707674430682647970409)
def q11EdgeS002G027082P08LogP2 : Rat := ((1120286471570259092073221283900068562298490641 : Rat) / 2705063334331184388536631957700135243526939627281)
def q11EdgeS002G027082P08LogP3 : Rat := ((37496750866952940353714164425042906148751328981423584956486398365689 : Rat) / 4449038425795550461092614483248079245169147191103762970416308449577127929)
def q11EdgeS002G027082P08LogP4 : Rat := ((1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881 : Rat) / 7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961)
def q11EdgeS002G027082P08LogP5 : Rat := ((42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649 : Rat) / 12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049)
def q11EdgeS002G027082P08LogP6 : Rat := ((1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721 : Rat) / 19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041)
theorem q11EdgeS002G027082P08LogH6_exact : hsum (q11EdgeS002G027082P08LogY ^ 2) 6 0 = q11EdgeS002G027082P08LogH6 := by
  have hBridge1 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt2 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge6 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge8 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P08LogH5_exact : hsum (q11EdgeS002G027082P08LogY ^ 2) 5 1 = q11EdgeS002G027082P08LogH5 := by
  have hBridge1 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt2 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge6 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge8 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33470680775422825153129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1644707674430682647970409 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH6)) = q11EdgeS002G027082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 5 0 q11EdgeS002G027082P08LogH6 q11EdgeS002G027082P08LogH5 q11EdgeS002G027082P08LogH6_exact hBridge32
theorem q11EdgeS002G027082P08LogH4_exact : hsum (q11EdgeS002G027082P08LogY ^ 2) 4 2 = q11EdgeS002G027082P08LogH4 := by
  have hBridge1 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt2 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge6 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge8 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogH4 = N3.frac (18393020545716314554052660) (162826059768637582149070491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18091784418737509127674499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33470680775422825153129 : Int) * (1 : Int) * (18091784418737509127674499 : Int) = (33470680775422825153129 : Int) * 1644707674430682647970409 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH5) = N3.frac (33470680775422825153129) (18091784418737509127674499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18091784418737509127674499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162826059768637582149070491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18091784418737509127674499 + (33470680775422825153129 : Int) * 9) * (162826059768637582149070491 : Int) = (18393020545716314554052660 : Int) * 9 * 18091784418737509127674499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH5)) = N3.frac (18393020545716314554052660) (162826059768637582149070491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162826059768637582149070491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162826059768637582149070491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18393020545716314554052660 : Int) * 162826059768637582149070491 = (18393020545716314554052660 : Int) * 162826059768637582149070491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH5)) = q11EdgeS002G027082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 4 1 q11EdgeS002G027082P08LogH5 q11EdgeS002G027082P08LogH4 q11EdgeS002G027082P08LogH5_exact hBridge32
theorem q11EdgeS002G027082P08LogH3_exact : hsum (q11EdgeS002G027082P08LogY ^ 2) 3 3 = q11EdgeS002G027082P08LogH3 := by
  have hBridge1 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt2 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge6 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge8 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogH3 = N3.frac (272110658533057503094265076677034845540351231512799) (1874608890691510781255885946686193723764169161705733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P08LogH4 = N3.frac (18393020545716314554052660) (162826059768637582149070491) := rfl
  have hInt19 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162826059768637582149070491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267801270098787254465126563812313389109167023100819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33470680775422825153129 : Int) * (18393020545716314554052660 : Int) * (267801270098787254465126563812313389109167023100819 : Int) = (615626919181464089876930409245922347312029773140 : Int) * 1644707674430682647970409 * 162826059768637582149070491 := rfl
  have hBridge23 : ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH4) = N3.frac (615626919181464089876930409245922347312029773140) (267801270098787254465126563812313389109167023100819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267801270098787254465126563812313389109167023100819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1874608890691510781255885946686193723764169161705733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 267801270098787254465126563812313389109167023100819 + (615626919181464089876930409245922347312029773140 : Int) * 7) * (1874608890691510781255885946686193723764169161705733 : Int) = (272110658533057503094265076677034845540351231512799 : Int) * 7 * 267801270098787254465126563812313389109167023100819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH4)) = N3.frac (272110658533057503094265076677034845540351231512799) (1874608890691510781255885946686193723764169161705733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1874608890691510781255885946686193723764169161705733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1874608890691510781255885946686193723764169161705733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272110658533057503094265076677034845540351231512799 : Int) * 1874608890691510781255885946686193723764169161705733 = (272110658533057503094265076677034845540351231512799 : Int) * 1874608890691510781255885946686193723764169161705733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH4)) = q11EdgeS002G027082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 3 2 q11EdgeS002G027082P08LogH4 q11EdgeS002G027082P08LogH3 q11EdgeS002G027082P08LogH4_exact hBridge32
theorem q11EdgeS002G027082P08LogH2_exact : hsum (q11EdgeS002G027082P08LogY ^ 2) 2 4 = q11EdgeS002G027082P08LogH2 := by
  have hBridge1 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt2 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge6 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge8 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogH2 = N3.frac (3128722274013066733045426807810630547457220066616839156138262095394441645152) (15415918145381582347685909184454594584511095017174538692492508777784748273985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P08LogH3 = N3.frac (272110658533057503094265076677034845540351231512799) (1874608890691510781255885946686193723764169161705733) := rfl
  have hInt19 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1874608890691510781255885946686193723764169161705733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3083183629076316469537181836890918916902219003434907738498501755556949654797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33470680775422825153129 : Int) * (272110658533057503094265076677034845540351231512799 : Int) * (3083183629076316469537181836890918916902219003434907738498501755556949654797 : Int) = (9107728987350052701648994183942326111000212636386283527952067967498398071 : Int) * 1644707674430682647970409 * 1874608890691510781255885946686193723764169161705733 := rfl
  have hBridge23 : ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH3) = N3.frac (9107728987350052701648994183942326111000212636386283527952067967498398071) (3083183629076316469537181836890918916902219003434907738498501755556949654797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3083183629076316469537181836890918916902219003434907738498501755556949654797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15415918145381582347685909184454594584511095017174538692492508777784748273985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3083183629076316469537181836890918916902219003434907738498501755556949654797 + (9107728987350052701648994183942326111000212636386283527952067967498398071 : Int) * 5) * (15415918145381582347685909184454594584511095017174538692492508777784748273985 : Int) = (3128722274013066733045426807810630547457220066616839156138262095394441645152 : Int) * 5 * 3083183629076316469537181836890918916902219003434907738498501755556949654797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH3)) = N3.frac (3128722274013066733045426807810630547457220066616839156138262095394441645152) (15415918145381582347685909184454594584511095017174538692492508777784748273985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15415918145381582347685909184454594584511095017174538692492508777784748273985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15415918145381582347685909184454594584511095017174538692492508777784748273985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3128722274013066733045426807810630547457220066616839156138262095394441645152 : Int) * 15415918145381582347685909184454594584511095017174538692492508777784748273985 = (3128722274013066733045426807810630547457220066616839156138262095394441645152 : Int) * 15415918145381582347685909184454594584511095017174538692492508777784748273985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH3)) = q11EdgeS002G027082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 2 3 q11EdgeS002G027082P08LogH3 q11EdgeS002G027082P08LogH2 q11EdgeS002G027082P08LogH3_exact hBridge32
theorem q11EdgeS002G027082P08LogH1_exact : hsum (q11EdgeS002G027082P08LogY ^ 2) 1 5 = q11EdgeS002G027082P08LogH1 := by
  have hBridge1 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt2 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge6 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge8 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogH1 = N3.frac (8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563) (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P08LogH2 = N3.frac (3128722274013066733045426807810630547457220066616839156138262095394441645152) (15415918145381582347685909184454594584511095017174538692492508777784748273985) := rfl
  have hInt19 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15415918145381582347685909184454594584511095017174538692492508777784748273985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33470680775422825153129 : Int) * (3128722274013066733045426807810630547457220066616839156138262095394441645152 : Int) * (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) = (104720464468446337275143312296603720059929792333119101810868068955394077825029509547066849080480608 : Int) * 1644707674430682647970409 * 15415918145381582347685909184454594584511095017174538692492508777784748273985 := rfl
  have hBridge23 : ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH2) = N3.frac (104720464468446337275143312296603720059929792333119101810868068955394077825029509547066849080480608) (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 + (104720464468446337275143312296603720059929792333119101810868068955394077825029509547066849080480608 : Int) * 3) * (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) = (8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563 : Int) * 3 * 25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH2)) = N3.frac (8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563) (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563 : Int) * 25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 = (8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563 : Int) * 25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH2)) = q11EdgeS002G027082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 1 4 q11EdgeS002G027082P08LogH2 q11EdgeS002G027082P08LogH1 q11EdgeS002G027082P08LogH2_exact hBridge32
theorem q11EdgeS002G027082P08LogH0_exact : hsum (q11EdgeS002G027082P08LogY ^ 2) 0 6 = q11EdgeS002G027082P08LogH0 := by
  have hBridge1 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt2 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge6 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge8 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P08LogH0 = N3.frac (41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412) (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P08LogH1 = N3.frac (8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563) (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865) := rfl
  have hInt19 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33470680775422825153129 : Int) * (8556280091836547868358465778773600671494026794211995056470342523603012688662168574313687124448650563 : Int) * (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) = (286384519578966587619878333885370365899675667090113463315468448643065004110275430306979597885231877248172622678997887061627 : Int) * 1644707674430682647970409 * 25354678882104304593249967399430990854302291005636627863978423363942855832511417194299860826104509865 := rfl
  have hBridge23 : ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH1) = N3.frac (286384519578966587619878333885370365899675667090113463315468448643065004110275430306979597885231877248172622678997887061627) (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 + (286384519578966587619878333885370365899675667090113463315468448643065004110275430306979597885231877248172622678997887061627 : Int) * 1) * (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) = (41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412 : Int) * 1 * 41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH1)) = N3.frac (41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412) (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412 : Int) * 41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 = (41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412 : Int) * 41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P08LogY ^ 2) * q11EdgeS002G027082P08LogH1)) = q11EdgeS002G027082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 0 5 q11EdgeS002G027082P08LogH1 q11EdgeS002G027082P08LogH0 q11EdgeS002G027082P08LogH1_exact hBridge32
theorem q11EdgeS002G027082P08LogP0_exact : (q11EdgeS002G027082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P08LogP0 := by
  have hBridge1 : q11EdgeS002G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P08LogP1_exact : (q11EdgeS002G027082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P08LogP1 := by
  have hBridge1 : q11EdgeS002G027082P08LogP1 = N3.frac (33470680775422825153129) (1644707674430682647970409) := rfl
  have hBridge2 : q11EdgeS002G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt4 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge8 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge10 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33470680775422825153129 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1 * 1644707674430682647970409 := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogP0 * (q11EdgeS002G027082P08LogY ^ 2)) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33470680775422825153129 : Int) * 1644707674430682647970409 = (33470680775422825153129 : Int) * 1644707674430682647970409 := rfl
  have hBridge19 : (q11EdgeS002G027082P08LogP0 * (q11EdgeS002G027082P08LogY ^ 2)) = q11EdgeS002G027082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 0 q11EdgeS002G027082P08LogP0 q11EdgeS002G027082P08LogP1 q11EdgeS002G027082P08LogP0_exact hBridge19
theorem q11EdgeS002G027082P08LogP2_exact : (q11EdgeS002G027082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P08LogP2 := by
  have hBridge1 : q11EdgeS002G027082P08LogP2 = N3.frac (1120286471570259092073221283900068562298490641) (2705063334331184388536631957700135243526939627281) := rfl
  have hBridge2 : q11EdgeS002G027082P08LogP1 = N3.frac (33470680775422825153129) (1644707674430682647970409) := rfl
  have hBridge3 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt4 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge8 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge10 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge9.trans hBridge8
  have hInt11 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2705063334331184388536631957700135243526939627281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33470680775422825153129 : Int) * (33470680775422825153129 : Int) * (2705063334331184388536631957700135243526939627281 : Int) = (1120286471570259092073221283900068562298490641 : Int) * 1644707674430682647970409 * 1644707674430682647970409 := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogP1 * (q11EdgeS002G027082P08LogY ^ 2)) = N3.frac (1120286471570259092073221283900068562298490641) (2705063334331184388536631957700135243526939627281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2705063334331184388536631957700135243526939627281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2705063334331184388536631957700135243526939627281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1120286471570259092073221283900068562298490641 : Int) * 2705063334331184388536631957700135243526939627281 = (1120286471570259092073221283900068562298490641 : Int) * 2705063334331184388536631957700135243526939627281 := rfl
  have hBridge19 : (q11EdgeS002G027082P08LogP1 * (q11EdgeS002G027082P08LogY ^ 2)) = q11EdgeS002G027082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 1 q11EdgeS002G027082P08LogP1 q11EdgeS002G027082P08LogP2 q11EdgeS002G027082P08LogP1_exact hBridge19
theorem q11EdgeS002G027082P08LogP3_exact : (q11EdgeS002G027082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P08LogP3 := by
  have hBridge1 : q11EdgeS002G027082P08LogP3 = N3.frac (37496750866952940353714164425042906148751328981423584956486398365689) (4449038425795550461092614483248079245169147191103762970416308449577127929) := rfl
  have hBridge2 : q11EdgeS002G027082P08LogP2 = N3.frac (1120286471570259092073221283900068562298490641) (2705063334331184388536631957700135243526939627281) := rfl
  have hBridge3 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt4 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge8 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge10 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge9.trans hBridge8
  have hInt11 : (2705063334331184388536631957700135243526939627281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4449038425795550461092614483248079245169147191103762970416308449577127929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1120286471570259092073221283900068562298490641 : Int) * (33470680775422825153129 : Int) * (4449038425795550461092614483248079245169147191103762970416308449577127929 : Int) = (37496750866952940353714164425042906148751328981423584956486398365689 : Int) * 2705063334331184388536631957700135243526939627281 * 1644707674430682647970409 := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogP2 * (q11EdgeS002G027082P08LogY ^ 2)) = N3.frac (37496750866952940353714164425042906148751328981423584956486398365689) (4449038425795550461092614483248079245169147191103762970416308449577127929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4449038425795550461092614483248079245169147191103762970416308449577127929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4449038425795550461092614483248079245169147191103762970416308449577127929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37496750866952940353714164425042906148751328981423584956486398365689 : Int) * 4449038425795550461092614483248079245169147191103762970416308449577127929 = (37496750866952940353714164425042906148751328981423584956486398365689 : Int) * 4449038425795550461092614483248079245169147191103762970416308449577127929 := rfl
  have hBridge19 : (q11EdgeS002G027082P08LogP2 * (q11EdgeS002G027082P08LogY ^ 2)) = q11EdgeS002G027082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 2 q11EdgeS002G027082P08LogP2 q11EdgeS002G027082P08LogP3 q11EdgeS002G027082P08LogP2_exact hBridge19
theorem q11EdgeS002G027082P08LogP4_exact : (q11EdgeS002G027082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P08LogP4 := by
  have hBridge1 : q11EdgeS002G027082P08LogP4 = N3.frac (1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881) (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961) := rfl
  have hBridge2 : q11EdgeS002G027082P08LogP3 = N3.frac (37496750866952940353714164425042906148751328981423584956486398365689) (4449038425795550461092614483248079245169147191103762970416308449577127929) := rfl
  have hBridge3 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt4 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge8 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge10 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge9.trans hBridge8
  have hInt11 : (4449038425795550461092614483248079245169147191103762970416308449577127929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37496750866952940353714164425042906148751328981423584956486398365689 : Int) * (33470680775422825153129 : Int) * (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 : Int) = (1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881 : Int) * 4449038425795550461092614483248079245169147191103762970416308449577127929 * 1644707674430682647970409 := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogP3 * (q11EdgeS002G027082P08LogY ^ 2)) = N3.frac (1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881) (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881 : Int) * 7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 = (1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881 : Int) * 7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 := rfl
  have hBridge19 : (q11EdgeS002G027082P08LogP3 * (q11EdgeS002G027082P08LogY ^ 2)) = q11EdgeS002G027082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 3 q11EdgeS002G027082P08LogP3 q11EdgeS002G027082P08LogP4 q11EdgeS002G027082P08LogP3_exact hBridge19
theorem q11EdgeS002G027082P08LogP5_exact : (q11EdgeS002G027082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P08LogP5 := by
  have hBridge1 : q11EdgeS002G027082P08LogP5 = N3.frac (42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649) (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049) := rfl
  have hBridge2 : q11EdgeS002G027082P08LogP4 = N3.frac (1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881) (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961) := rfl
  have hBridge3 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt4 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge8 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge10 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge9.trans hBridge8
  have hInt11 : (7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1255041778383340932953941723577168522380055448228975673463361188233096734119753146764590881 : Int) * (33470680775422825153129 : Int) * (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 : Int) = (42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649 : Int) * 7317367642742945048556989148464932425484066668293399094943267926101834295097090099365039199452961 * 1644707674430682647970409 := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogP4 * (q11EdgeS002G027082P08LogY ^ 2)) = N3.frac (42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649) (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649 : Int) * 12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 = (42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649 : Int) * 12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 := rfl
  have hBridge19 : (q11EdgeS002G027082P08LogP4 * (q11EdgeS002G027082P08LogY ^ 2)) = q11EdgeS002G027082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 4 q11EdgeS002G027082P08LogP4 q11EdgeS002G027082P08LogP5 q11EdgeS002G027082P08LogP4_exact hBridge19
theorem q11EdgeS002G027082P08LogP6_exact : (q11EdgeS002G027082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P08LogP6 := by
  have hBridge1 : q11EdgeS002G027082P08LogP6 = N3.frac (1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721) (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041) := rfl
  have hBridge2 : q11EdgeS002G027082P08LogP5 = N3.frac (42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649) (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049) := rfl
  have hBridge3 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hInt4 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge8 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge10 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge9.trans hBridge8
  have hInt11 : (12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42007102724087763177020289819843562822536937604595169480165728360861628673603002716709399874731430525173862016649 : Int) * (33470680775422825153129 : Int) * (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 : Int) = (1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721 : Int) * 12034930718650075403271504009729605858521369980326080674104487099047251838191104732163451301114001766636604519969715431049 * 1644707674430682647970409 := rfl
  have hBridge15 : (q11EdgeS002G027082P08LogP5 * (q11EdgeS002G027082P08LogY ^ 2)) = N3.frac (1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721) (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721 : Int) * 19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 = (1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721 : Int) * 19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 := rfl
  have hBridge19 : (q11EdgeS002G027082P08LogP5 * (q11EdgeS002G027082P08LogY ^ 2)) = q11EdgeS002G027082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08LogY ^ 2) 5 q11EdgeS002G027082P08LogP5 q11EdgeS002G027082P08LogP6 q11EdgeS002G027082P08LogP5_exact hBridge19
def q11EdgeS002G027082P08LogPositive : QI := ⟨((315856694393 : Rat) / 1099511627776), ((39482086805 : Rat) / 137438953472)⟩
theorem q11EdgeS002G027082P08LogPositive_exact : logPos q11EdgeS002G027082P08LogArgument q11EdgeS002G027082P08LogK = q11EdgeS002G027082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P08LogArgument q11EdgeS002G027082P08LogK q11EdgeS002G027082P08LogDown q11EdgeS002G027082P08LogUp q11EdgeS002G027082P08LogY q11EdgeS002G027082P08LogH0 q11EdgeS002G027082P08LogP6 q11EdgeS002G027082P08LogPositive
    q11EdgeS002G027082P08LogDown_exact q11EdgeS002G027082P08LogUp_exact q11EdgeS002G027082P08LogY_exact q11EdgeS002G027082P08LogH0_exact q11EdgeS002G027082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P08LogDown = N3.frac (732705754515) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082P08LogUp = N3.frac (1465411509031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P08LogY = N3.frac (182949940627) (1282461568403) := rfl
  have hBridge7 : q11EdgeS002G027082P08LogH0 = N3.frac (41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412) (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785) := rfl
  have hBridge8 : q11EdgeS002G027082P08LogP6 = N3.frac (1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721) (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732705754515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732705754514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1282461568403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282461568402 rfl
  have hInt15 : (0 : Int) * 1282461568403 ≤ (182949940627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182949940627 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G027082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182949940627 : Int) * (41987419459701477859955639727598454665676222648919982999087516246841792623442453327253338356245247998644007284374061855646412 : Int) * (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 : Int) = (7681595897233329793623039309017939734382416068425543555356910492536603836721043404572216853262609896002811709185590121349336520105580324 : Int) * 1282461568403 * 41701034940122511272335761393713084299776546981829869535772047798198727619332177896946358758360016121395834661695063968584785 := rfl
  have hBridge21 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0) = N3.frac (7681595897233329793623039309017939734382416068425543555356910492536603836721043404572216853262609896002811709185590121349336520105580324) (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7681595897233329793623039309017939734382416068425543555356910492536603836721043404572216853262609896002811709185590121349336520105580324 : Int) * (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 : Int) = (15363191794466659587246078618035879468764832136851087110713820985073207673442086809144433706525219792005623418371180242698673040211160648 : Int) * 1 * 53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) = N3.frac (15363191794466659587246078618035879468764832136851087110713820985073207673442086809144433706525219792005623418371180242698673040211160648) (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25384971074631241329943286634775322415768648201830343322967491839641236522703080348404134791222825957037131457621754246002413251377600490005103551066823391523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182949940627 : Int) * (1406006325578336084023663977760124843248807128482762202872571459051268358703231909326734608432807554976211947462712277319512930172444721 : Int) * (25384971074631241329943286634775322415768648201830343322967491839641236522703080348404134791222825957037131457621754246002413251377600490005103551066823391523 : Int) = (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067 : Int) * 1282461568403 * 19793942914205349766487919175509118249100212839627922127797781478734129666155599052574048264217056449490155566577743679155290327326220888431829041 := rfl
  have hBridge31 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) = N3.frac (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067) (25384971074631241329943286634775322415768648201830343322967491839641236522703080348404134791222825957037131457621754246002413251377600490005103551066823391523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1282461568403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182949940627 : Int) * (182949940627 : Int) * (1644707674430682647970409 : Int) = (33470680775422825153129 : Int) * 1282461568403 * 1282461568403 := rfl
  have hBridge36 : (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) = N3.frac (33470680775422825153129) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G027082P08LogY ^ 2) = (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogY) := pow_two q11EdgeS002G027082P08LogY
  have hBridge38 : (q11EdgeS002G027082P08LogY ^ 2) = N3.frac (33470680775422825153129) (1644707674430682647970409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1644707674430682647970409 - (33470680775422825153129 : Int) * 1) * (1644707674430682647970409 : Int) = (1611236993655259822817280 : Int) * 1 * 1644707674430682647970409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2)) = N3.frac (1611236993655259822817280) (1644707674430682647970409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25384971074631241329943286634775322415768648201830343322967491839641236522703080348404134791222825957037131457621754246002413251377600490005103551066823391523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1644707674430682647970409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24868373337208734050883994728040431070142677630053577317960452310404325495571101238784078236715366042617721287423546847247584109608100538807538836419284828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1611236993655259822817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067 : Int) * 1644707674430682647970409 * (24868373337208734050883994728040431070142677630053577317960452310404325495571101238784078236715366042617721287423546847247584109608100538807538836419284828160 : Int) = (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067 : Int) * 25384971074631241329943286634775322415768648201830343322967491839641236522703080348404134791222825957037131457621754246002413251377600490005103551066823391523 * (1611236993655259822817280 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))) = N3.frac (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067) (24868373337208734050883994728040431070142677630053577317960452310404325495571101238784078236715366042617721287423546847247584109608100538807538836419284828160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24868373337208734050883994728040431070142677630053577317960452310404325495571101238784078236715366042617721287423546847247584109608100538807538836419284828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067 : Int) * (12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 : Int) = (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067 : Int) * 1 * 24868373337208734050883994728040431070142677630053577317960452310404325495571101238784078236715366042617721287423546847247584109608100538807538836419284828160 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2)))) = N3.frac (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067) (12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G027082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G027082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G027082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465411509031 : Int) * 549755813888 - (732705754515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G027082P08LogUp - q11EdgeS002G027082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465411509030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732705754515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1465411509030 : Int) = (1 : Int) * 1099511627776 * (732705754515 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G027082P08LogUp - q11EdgeS002G027082P08LogDown) / q11EdgeS002G027082P08LogDown) = N3.frac (1) (1465411509030) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15363191794466659587246078618035879468764832136851087110713820985073207673442086809144433706525219792005623418371180242698673040211160648 : Int) * 12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 - (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067 : Int) * 53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355) * (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) = (117874966467062007442494795641021429089904083734035556608272784557815524516820891369055882146167409397791841816107603902530501734825539650979935971321058288253 : Int) * 53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 * 12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) = N3.frac (117874966467062007442494795641021429089904083734035556608272784557815524516820891369055882146167409397791841816107603902530501734825539650979935971321058288253) (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G027082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((117874966467062007442494795641021429089904083734035556608272784557815524516820891369055882146167409397791841816107603902530501734825539650979935971321058288253 : Int) * 1 + (0 : Int) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640) * (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) = (117874966467062007442494795641021429089904083734035556608272784557815524516820891369055882146167409397791841816107603902530501734825539650979935971321058288253 : Int) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) + ((q11EdgeS002G027082P08LogK : Rat) * L2.lo)) = N3.frac (117874966467062007442494795641021429089904083734035556608272784557815524516820891369055882146167409397791841816107603902530501734825539650979935971321058288253) (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (82065632012788822367917182602533422531470836179176805149269492624334274135384634087987458181160707940638480248497704595917027561706731778064878160183639932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15363191794466659587246078618035879468764832136851087110713820985073207673442086809144433706525219792005623418371180242698673040211160648 : Int) * 12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 + (257228773785743018009581007994213488520476945944495705608496677280244307973800016524337944156568235701815014185671254431988849283607558578389580067 : Int) * 53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355) * (82065632012788822367917182602533422531470836179176805149269492624334274135384634087987458181160707940638480248497704595917027561706731778064878160183639932928 : Int) = (23574993296807821302470766965930755123504434795277407008121900225595261043463403139065336647354742742425069074485478967756960905467360740739606967498954114535 : Int) * 53479974673337818999286767622206459274873985464753150427759089932765023060967739209163637357606301963169666965828722643674656891382548355 * 12434186668604367025441997364020215535071338815026788658980226155202162747785550619392039118357683021308860643711773423623792054804050269403769418209642414080 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) = N3.frac (23574993296807821302470766965930755123504434795277407008121900225595261043463403139065336647354742742425069074485478967756960905467360740739606967498954114535) (82065632012788822367917182602533422531470836179176805149269492624334274135384634087987458181160707940638480248497704595917027561706731778064878160183639932928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (82065632012788822367917182602533422531470836179176805149269492624334274135384634087987458181160707940638480248497704595917027561706731778064878160183639932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465411509030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23574993296807821302470766965930755123504434795277407008121900225595261043463403139065336647354742742425069074485478967756960905467360740739606967498954114535 : Int) * 1465411509030 + (1 : Int) * 82065632012788822367917182602533422531470836179176805149269492624334274135384634087987458181160707940638480248497704595917027561706731778064878160183639932928) * (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) = (117874966484319115340956220159344477775861743867063502413826773986551779444307276861528029984524619282823491412839206576527976688302334903835188750680128101763 : Int) * 82065632012788822367917182602533422531470836179176805149269492624334274135384634087987458181160707940638480248497704595917027561706731778064878160183639932928 * 1465411509030 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) + ((q11EdgeS002G027082P08LogUp - q11EdgeS002G027082P08LogDown) / q11EdgeS002G027082P08LogDown)) = N3.frac (117874966484319115340956220159344477775861743867063502413826773986551779444307276861528029984524619282823491412839206576527976688302334903835188750680128101763) (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G027082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((117874966484319115340956220159344477775861743867063502413826773986551779444307276861528029984524619282823491412839206576527976688302334903835188750680128101763 : Int) * 1 + (0 : Int) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640) * (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Int) = (117874966484319115340956220159344477775861743867063502413826773986551779444307276861528029984524619282823491412839206576527976688302334903835188750680128101763 : Int) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) + ((q11EdgeS002G027082P08LogUp - q11EdgeS002G027082P08LogDown) / q11EdgeS002G027082P08LogDown)) + ((q11EdgeS002G027082P08LogK : Rat) * L2.hi)) = N3.frac (117874966484319115340956220159344477775861743867063502413826773986551779444307276861528029984524619282823491412839206576527976688302334903835188750680128101763) (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315856694393 : Int) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 ≤ (117874966467062007442494795641021429089904083734035556608272784557815524516820891369055882146167409397791841816107603902530501734825539650979935971321058288253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81581019875778703558062717482575714927159428089588541791311840934630778645977879121417876638223689513044733669581357233215365451281703503952156358080680951808 rfl
  have hInt114 : (117874966467062007442494795641021429089904083734035556608272784557815524516820891369055882146167409397791841816107603902530501734825539650979935971321058288253 : Int) * 1099511627776 < ((315856694393 : Int)+1) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328747140188165408281523195530091397730194752806295483955035622187040592030945291318519414267579850190147667572907165746369772357251955386372234442837518712831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) + ((q11EdgeS002G027082P08LogK : Rat) * L2.lo))) = N3.frac (315856694393) 1099511627776 := root129_rdn_cert (315856694393 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315856694440 : Int)-1) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 < (117874966484319115340956220159344477775861743867063502413826773986551779444307276861528029984524619282823491412839206576527976688302334903835188750680128101763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180876453077736957022242717416093258970604499241101855699824543244404284414194702979358065408087728547012701983347255183360045369481889694069204157448352432127 rfl
  have hInt118 : (117874966484319115340956220159344477775861743867063502413826773986551779444307276861528029984524619282823491412839206576527976688302334903835188750680128101763 : Int) * 1099511627776 ≤ (315856694440 : Int) * 410328160063944111839585913012667112657354180895884025746347463121671370676923170439937290905803539703192401242488522979585137808533658890324390800918199664640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229451706986207154817343195596573853686749681654782170046522919877267086262728467460579225497715811156179699259141267796225092439051769196255186643469847232512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) + ((q11EdgeS002G027082P08LogUp - q11EdgeS002G027082P08LogDown) / q11EdgeS002G027082P08LogDown)) + ((q11EdgeS002G027082P08LogK : Rat) * L2.hi))) = N3.frac (315856694440) 1099511627776 := root129_rup_cert (315856694440 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G027082P08LogPositive.lo = N3.frac (315856694393) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G027082P08LogPositive.hi = N3.frac (39482086805) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315856694393 : Int) * 1099511627776 = (315856694393 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) + ((q11EdgeS002G027082P08LogK : Rat) * L2.lo))) = q11EdgeS002G027082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315856694440 : Int) * 137438953472 = (39482086805 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P08LogY * q11EdgeS002G027082P08LogP6) / ((1 : Rat) - (q11EdgeS002G027082P08LogY ^ 2))))) + ((q11EdgeS002G027082P08LogUp - q11EdgeS002G027082P08LogDown) / q11EdgeS002G027082P08LogDown)) + ((q11EdgeS002G027082P08LogK : Rat) * L2.hi))) = q11EdgeS002G027082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G027082P08LogValue : QI := ⟨((315856694393 : Rat) / 1099511627776), ((39482086805 : Rat) / 137438953472)⟩
theorem q11EdgeS002G027082P08LogValue_exact : logI q11EdgeS002G027082P08LogArgument = q11EdgeS002G027082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P08LogArgument q11EdgeS002G027082P08LogK q11EdgeS002G027082P08LogPositive q11EdgeS002G027082P08LogValue q11EdgeS002G027082P08LogK_exact q11EdgeS002G027082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P08LogArgument = N3.frac (33776244751662073617910678138584470241981121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (33776244751662073617910678138584470241981121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33776244751662073617910678138584470241981120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P08LogPositive.lo = N3.frac (315856694393) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082P08LogPositive.hi = N3.frac (39482086805) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G027082P08LogValue.lo = N3.frac (315856694393) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082P08LogValue.hi = N3.frac (39482086805) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315856694393 : Int) * 1099511627776 = (315856694393 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082P08LogPositive.lo = q11EdgeS002G027082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39482086805 : Int) * 137438953472 = (39482086805 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G027082P08LogPositive.hi = q11EdgeS002G027082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P08AtanMagnitude : Rat := ((5734188949985590958239 : Rat) / 946214477550000000000)
def q11EdgeS002G027082P08AtanReduced : Rat := ((946214477550000000000 : Rat) / 5734188949985590958239)
def q11EdgeS002G027082P08AtanRatio : Rat := ((-1949331039785590958239 : Rat) / 23882970277492363832956)
def q11EdgeS002G027082P08AtanDown : Rat := ((-22435569359 : Rat) / 274877906944)
def q11EdgeS002G027082P08AtanUp : Rat := ((-89742277435 : Rat) / 1099511627776)
def q11EdgeS002G027082P08AtanIndex : Nat := 1
theorem q11EdgeS002G027082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P08AtanArgument = q11EdgeS002G027082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P08AtanArgument = N3.frac (5734188949985590958239) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (5734188949985590958239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5734188949985590958239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P08AtanMagnitude = N3.frac (5734188949985590958239) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5734188949985590958239 : Int) * 946214477550000000000 = (5734188949985590958239 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082P08AtanArgument = q11EdgeS002G027082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P08AtanMagnitude = q11EdgeS002G027082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P08AtanMagnitude = N3.frac (5734188949985590958239) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (5734188949985590958239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4787974472435590958238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (5734188949985590958239 : Int) = (946214477550000000000 : Int) * 1 * (5734188949985590958239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P08AtanMagnitude) = N3.frac (946214477550000000000) (5734188949985590958239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P08AtanReduced = N3.frac (946214477550000000000) (5734188949985590958239) := rfl
  have hInt14 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 5734188949985590958239 = (946214477550000000000 : Int) * 5734188949985590958239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P08AtanMagnitude) = q11EdgeS002G027082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P08AtanIndex_exact : atIdx q11EdgeS002G027082P08AtanReduced = q11EdgeS002G027082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P08AtanReduced = N3.frac (946214477550000000000) (5734188949985590958239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5734188949985590958239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5734188949985590958238 rfl
  have hInt12 : (1 : Int) * 5734188949985590958239 ≤ (946214477550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1835526870414409041761 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G027082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5734188949985590958239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5734188949985590958238 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (946214477550000000000 : Int) * 8 < (3 : Int) * 5734188949985590958239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9632851029556772874716 rfl
  have hBridge25 : q11EdgeS002G027082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G027082P08AtanIndex]
theorem q11EdgeS002G027082P08AtanRatio_exact : (q11EdgeS002G027082P08AtanReduced - (q11EdgeS002G027082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P08AtanReduced * ((q11EdgeS002G027082P08AtanIndex : Rat) / 4)) = q11EdgeS002G027082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P08AtanReduced = N3.frac (946214477550000000000) (5734188949985590958239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G027082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G027082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G027082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22936755799942363832956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 4 - (1 : Int) * 5734188949985590958239) * (22936755799942363832956 : Int) = (-1949331039785590958239 : Int) * 5734188949985590958239 * 4 := rfl
  have hBridge16 : (q11EdgeS002G027082P08AtanReduced - ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1949331039785590958239) (22936755799942363832956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (1 : Int) * (5734188949985590958239 : Int) = (236553619387500000000 : Int) * 5734188949985590958239 * 4 := rfl
  have hBridge22 : (q11EdgeS002G027082P08AtanReduced * ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (236553619387500000000) (5734188949985590958239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5734188949985590958239 + (236553619387500000000 : Int) * 1) * (5734188949985590958239 : Int) = (5970742569373090958239 : Int) * 1 * 5734188949985590958239 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P08AtanReduced * ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5970742569373090958239) (5734188949985590958239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22936755799942363832956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5734188949985590958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23882970277492363832956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5970742569373090958239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1949331039785590958239 : Int) * 5734188949985590958239 * (23882970277492363832956 : Int) = (-1949331039785590958239 : Int) * 22936755799942363832956 * (5970742569373090958239 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P08AtanReduced - ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P08AtanReduced * ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1949331039785590958239) (23882970277492363832956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P08AtanRatio = N3.frac (-1949331039785590958239) (23882970277492363832956) := rfl
  have hInt35 : (23882970277492363832956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23882970277492363832956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1949331039785590958239 : Int) * 23882970277492363832956 = (-1949331039785590958239 : Int) * 23882970277492363832956 := rfl
  have hBridge38 : ((q11EdgeS002G027082P08AtanReduced - ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P08AtanReduced * ((q11EdgeS002G027082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P08AtanDown_exact : rdn q11EdgeS002G027082P08AtanRatio = q11EdgeS002G027082P08AtanDown := by
  have hBridge1 : q11EdgeS002G027082P08AtanRatio = N3.frac (-1949331039785590958239) (23882970277492363832956) := rfl
  have hInt2 : 0 < (23882970277492363832956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-89742277436 : Int) * 23882970277492363832956 ≤ (-1949331039785590958239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523888945119183534352 rfl
  have hInt4 : (-1949331039785590958239 : Int) * 1099511627776 < ((-89742277436 : Int)+1) * 23882970277492363832956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14359081332373180298603 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P08AtanRatio) = N3.frac (-89742277436) 1099511627776 := root129_rdn_cert (-89742277436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89742277436 : Int) * 274877906944 = (-22435569359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P08AtanRatio) = q11EdgeS002G027082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P08AtanUp_exact : rup q11EdgeS002G027082P08AtanRatio = q11EdgeS002G027082P08AtanUp := by
  have hBridge1 : q11EdgeS002G027082P08AtanRatio = N3.frac (-1949331039785590958239) (23882970277492363832956) := rfl
  have hInt2 : 0 < (23882970277492363832956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-89742277435 : Int)-1) * 23882970277492363832956 < (-1949331039785590958239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9523888945119183534351 rfl
  have hInt4 : (-1949331039785590958239 : Int) * 1099511627776 ≤ (-89742277435 : Int) * 23882970277492363832956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14359081332373180298604 rfl
  have hBridge5 : (rup q11EdgeS002G027082P08AtanRatio) = N3.frac (-89742277435) 1099511627776 := root129_rup_cert (-89742277435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P08AtanUp = N3.frac (-89742277435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89742277435 : Int) * 1099511627776 = (-89742277435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P08AtanRatio) = q11EdgeS002G027082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P08AtanH0 : Rat := ((1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G027082P08AtanH1 : Rat := ((5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G027082P08AtanH2 : Rat := ((42502394742480522843798792310618212178823769402571795555491190497338419 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G027082P08AtanH3 : Rat := ((562277552700888359249186622035567046429146412415 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G027082P08AtanH4 : Rat := ((826606308032895060572567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G027082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P08AtanP1 : Rat := ((503354772462499670881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G027082P08AtanP2 : Rat := ((253366026960774816986667533829033319316161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G027082P08AtanP3 : Rat := ((127532998850568365029450689083402095985685259976399442484407841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G027082P08AtanP4 : Rat := ((64194343617888071444666745014729964582488848252346270779003886337997767436675777921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G027082P08AtanP5 : Rat := ((32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G027082P08AtanP6 : Rat := ((16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G027082P08AtanH6_exact : hsum (-q11EdgeS002G027082P08AtanDown ^ 2) 6 0 = q11EdgeS002G027082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge8 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (-503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P08AtanH5_exact : hsum (-q11EdgeS002G027082P08AtanDown ^ 2) 5 1 = q11EdgeS002G027082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge8 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (-503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-503354772462499670881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH6)) = q11EdgeS002G027082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P08AtanDown ^ 2) 5 0 q11EdgeS002G027082P08AtanH6 q11EdgeS002G027082P08AtanH5 q11EdgeS002G027082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9a05540af91f4da : q11EdgeS002G027082P08AtanH4 = N3.frac (826606308032895060572567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanH4_exact : hsum (-q11EdgeS002G027082P08AtanDown ^ 2) 4 2 = q11EdgeS002G027082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge8 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (-503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P08AtanH4 = N3.frac (826606308032895060572567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9a05540af91f4da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-503354772462499670881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-503354772462499670881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH5) = N3.frac (-503354772462499670881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-503354772462499670881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826606308032895060572567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH5)) = N3.frac (826606308032895060572567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826606308032895060572567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826606308032895060572567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH5)) = q11EdgeS002G027082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P08AtanDown ^ 2) 4 1 q11EdgeS002G027082P08AtanH5 q11EdgeS002G027082P08AtanH4 q11EdgeS002G027082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78221dffb83ebc3b : q11EdgeS002G027082P08AtanH3 = N3.frac (562277552700888359249186622035567046429146412415) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanH3_exact : hsum (-q11EdgeS002G027082P08AtanDown ^ 2) 3 3 = q11EdgeS002G027082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge8 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (-503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P08AtanH3 = N3.frac (562277552700888359249186622035567046429146412415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78221dffb83ebc3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P08AtanH4 = N3.frac (826606308032895060572567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9a05540af91f4da
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-503354772462499670881 : Int) * (826606308032895060572567 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-416076230095964807127803123776146796917321527 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH4) = N3.frac (-416076230095964807127803123776146796917321527) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-416076230095964807127803123776146796917321527 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562277552700888359249186622035567046429146412415 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH4)) = N3.frac (562277552700888359249186622035567046429146412415) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562277552700888359249186622035567046429146412415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562277552700888359249186622035567046429146412415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH4)) = q11EdgeS002G027082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P08AtanDown ^ 2) 3 2 q11EdgeS002G027082P08AtanH4 q11EdgeS002G027082P08AtanH3 q11EdgeS002G027082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_506323984c6f3aa0 : q11EdgeS002G027082P08AtanH2 = N3.frac (42502394742480522843798792310618212178823769402571795555491190497338419) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanH2_exact : hsum (-q11EdgeS002G027082P08AtanDown ^ 2) 2 4 = q11EdgeS002G027082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge8 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (-503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P08AtanH2 = N3.frac (42502394742480522843798792310618212178823769402571795555491190497338419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_506323984c6f3aa0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P08AtanH3 = N3.frac (562277552700888359249186622035567046429146412415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78221dffb83ebc3b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-503354772462499670881 : Int) * (562277552700888359249186622035567046429146412415 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-40432155657218118190751917444176561643493472546494250915385627483945 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH3) = N3.frac (-40432155657218118190751917444176561643493472546494250915385627483945) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-40432155657218118190751917444176561643493472546494250915385627483945 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42502394742480522843798792310618212178823769402571795555491190497338419 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH3)) = N3.frac (42502394742480522843798792310618212178823769402571795555491190497338419) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42502394742480522843798792310618212178823769402571795555491190497338419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42502394742480522843798792310618212178823769402571795555491190497338419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH3)) = q11EdgeS002G027082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P08AtanDown ^ 2) 2 3 q11EdgeS002G027082P08AtanH3 q11EdgeS002G027082P08AtanH2 q11EdgeS002G027082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff0dde9e8be37957 : q11EdgeS002G027082P08AtanH1 = N3.frac (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanH1_exact : hsum (-q11EdgeS002G027082P08AtanDown ^ 2) 1 5 = q11EdgeS002G027082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge8 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (-503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P08AtanH1 = N3.frac (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff0dde9e8be37957
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P08AtanH2 = N3.frac (42502394742480522843798792310618212178823769402571795555491190497338419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_506323984c6f3aa0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-503354772462499670881 : Int) * (42502394742480522843798792310618212178823769402571795555491190497338419 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-21393783234712625870532719282196326985765658330162721631854174980184240679899361493976877139 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH2) = N3.frac (-21393783234712625870532719282196326985765658330162721631854174980184240679899361493976877139) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-21393783234712625870532719282196326985765658330162721631854174980184240679899361493976877139 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH2)) = N3.frac (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH2)) = q11EdgeS002G027082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P08AtanDown ^ 2) 1 4 q11EdgeS002G027082P08AtanH2 q11EdgeS002G027082P08AtanH1 q11EdgeS002G027082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9719d783dcad58e4 : q11EdgeS002G027082P08AtanH0 = N3.frac (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanH0_exact : hsum (-q11EdgeS002G027082P08AtanDown ^ 2) 0 6 = q11EdgeS002G027082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge8 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (-503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P08AtanH0 = N3.frac (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9719d783dcad58e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P08AtanH1 = N3.frac (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff0dde9e8be37957
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-503354772462499670881 : Int) * (5356381194288330641878163898118562018190110900947908980047556611315382390695309542830192195501 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-2696160037273414911974727479603658292214354073731262735505888701442886251822832452589959247591967744461187308906381 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH1) = N3.frac (-2696160037273414911974727479603658292214354073731262735505888701442886251822832452589959247591967744461187308906381) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-2696160037273414911974727479603658292214354073731262735505888701442886251822832452589959247591967744461187308906381 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH1)) = N3.frac (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P08AtanDown ^ 2)) * q11EdgeS002G027082P08AtanH1)) = q11EdgeS002G027082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P08AtanDown ^ 2) 0 5 q11EdgeS002G027082P08AtanH1 q11EdgeS002G027082P08AtanH0 q11EdgeS002G027082P08AtanH1_exact hBridge33
theorem q11EdgeS002G027082P08AtanP0_exact : (q11EdgeS002G027082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a6ff1f131d886f6 : q11EdgeS002G027082P08AtanP1 = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanP1_exact : (q11EdgeS002G027082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P08AtanP1 = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6a6ff1f131d886f6
  have hBridge2 : q11EdgeS002G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge10 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (503354772462499670881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08AtanP0 * (q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503354772462499670881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (503354772462499670881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P08AtanP0 * (q11EdgeS002G027082P08AtanDown ^ 2)) = q11EdgeS002G027082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08AtanDown ^ 2) 0 q11EdgeS002G027082P08AtanP0 q11EdgeS002G027082P08AtanP1 q11EdgeS002G027082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_86d9f37ce30f9de3 : q11EdgeS002G027082P08AtanP2 = N3.frac (253366026960774816986667533829033319316161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanP2_exact : (q11EdgeS002G027082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P08AtanP2 = N3.frac (253366026960774816986667533829033319316161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_86d9f37ce30f9de3
  have hBridge2 : q11EdgeS002G027082P08AtanP1 = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6a6ff1f131d886f6
  have hBridge3 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge10 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (503354772462499670881 : Int) * (503354772462499670881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (253366026960774816986667533829033319316161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08AtanP1 * (q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (253366026960774816986667533829033319316161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253366026960774816986667533829033319316161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (253366026960774816986667533829033319316161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P08AtanP1 * (q11EdgeS002G027082P08AtanDown ^ 2)) = q11EdgeS002G027082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08AtanDown ^ 2) 1 q11EdgeS002G027082P08AtanP1 q11EdgeS002G027082P08AtanP2 q11EdgeS002G027082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_13226131227b8663 : q11EdgeS002G027082P08AtanP3 = N3.frac (127532998850568365029450689083402095985685259976399442484407841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanP3_exact : (q11EdgeS002G027082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P08AtanP3 = N3.frac (127532998850568365029450689083402095985685259976399442484407841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_13226131227b8663
  have hBridge2 : q11EdgeS002G027082P08AtanP2 = N3.frac (253366026960774816986667533829033319316161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_86d9f37ce30f9de3
  have hBridge3 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge10 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253366026960774816986667533829033319316161 : Int) * (503354772462499670881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (127532998850568365029450689083402095985685259976399442484407841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08AtanP2 * (q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (127532998850568365029450689083402095985685259976399442484407841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127532998850568365029450689083402095985685259976399442484407841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (127532998850568365029450689083402095985685259976399442484407841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P08AtanP2 * (q11EdgeS002G027082P08AtanDown ^ 2)) = q11EdgeS002G027082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08AtanDown ^ 2) 2 q11EdgeS002G027082P08AtanP2 q11EdgeS002G027082P08AtanP3 q11EdgeS002G027082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_754bac3971faf88f : q11EdgeS002G027082P08AtanP4 = N3.frac (64194343617888071444666745014729964582488848252346270779003886337997767436675777921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanP4_exact : (q11EdgeS002G027082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P08AtanP4 = N3.frac (64194343617888071444666745014729964582488848252346270779003886337997767436675777921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_754bac3971faf88f
  have hBridge2 : q11EdgeS002G027082P08AtanP3 = N3.frac (127532998850568365029450689083402095985685259976399442484407841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_13226131227b8663
  have hBridge3 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge10 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127532998850568365029450689083402095985685259976399442484407841 : Int) * (503354772462499670881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (64194343617888071444666745014729964582488848252346270779003886337997767436675777921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08AtanP3 * (q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (64194343617888071444666745014729964582488848252346270779003886337997767436675777921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64194343617888071444666745014729964582488848252346270779003886337997767436675777921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (64194343617888071444666745014729964582488848252346270779003886337997767436675777921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P08AtanP3 * (q11EdgeS002G027082P08AtanDown ^ 2)) = q11EdgeS002G027082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08AtanDown ^ 2) 3 q11EdgeS002G027082P08AtanP3 q11EdgeS002G027082P08AtanP4 q11EdgeS002G027082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac031144dbf47ff6 : q11EdgeS002G027082P08AtanP5 = N3.frac (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanP5_exact : (q11EdgeS002G027082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P08AtanP5 = N3.frac (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ac031144dbf47ff6
  have hBridge2 : q11EdgeS002G027082P08AtanP4 = N3.frac (64194343617888071444666745014729964582488848252346270779003886337997767436675777921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_754bac3971faf88f
  have hBridge3 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge10 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64194343617888071444666745014729964582488848252346270779003886337997767436675777921 : Int) * (503354772462499670881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08AtanP4 * (q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P08AtanP4 * (q11EdgeS002G027082P08AtanDown ^ 2)) = q11EdgeS002G027082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08AtanDown ^ 2) 4 q11EdgeS002G027082P08AtanP4 q11EdgeS002G027082P08AtanP5 q11EdgeS002G027082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_50e47e8bc8d2b7f0 : q11EdgeS002G027082P08AtanP6 = N3.frac (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanP6_exact : (q11EdgeS002G027082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P08AtanP6 = N3.frac (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_50e47e8bc8d2b7f0
  have hBridge2 : q11EdgeS002G027082P08AtanP5 = N3.frac (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ac031144dbf47ff6
  have hBridge3 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22435569359 : Int) * (-22435569359 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (503354772462499670881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P08AtanDown ^ 2) = (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanDown) := pow_two q11EdgeS002G027082P08AtanDown
  have hBridge10 : (q11EdgeS002G027082P08AtanDown ^ 2) = N3.frac (503354772462499670881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32312529225161568119244995920325721736024905521092234485578665866113786080940860397322915309167146418401 : Int) * (503354772462499670881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P08AtanP5 * (q11EdgeS002G027082P08AtanDown ^ 2)) = N3.frac (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P08AtanP5 * (q11EdgeS002G027082P08AtanDown ^ 2)) = q11EdgeS002G027082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P08AtanDown ^ 2) 5 q11EdgeS002G027082P08AtanP5 q11EdgeS002G027082P08AtanP6 q11EdgeS002G027082P08AtanP5_exact hBridge19
def q11EdgeS002G027082P08AtanSeries : QI := ⟨((-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273 : Rat) / (6435 * 2 ^ 494)), ((-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G027082P08AtanShifted : QI := ⟨((5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063 : Rat) / (613689422607421875 * 2 ^ 494)), ((5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS002G027082P08AtanPositive : QI := ⟨((44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599 : Rat) / (613689422607421875 * 2 ^ 494)), ((44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS002G027082P08AtanValue : QI := ⟨((1547295724687 : Rat) / 1099511627776), ((1547295724689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81b906c9dd8c3ce9 : q11EdgeS002G027082P08AtanSeries.lo = N3.frac (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60bd6df5f0537ad5 : q11EdgeS002G027082P08AtanSeries.hi = N3.frac (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanSeries_exact : atser q11EdgeS002G027082P08AtanRatio = q11EdgeS002G027082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P08AtanRatio q11EdgeS002G027082P08AtanDown q11EdgeS002G027082P08AtanUp q11EdgeS002G027082P08AtanH0 q11EdgeS002G027082P08AtanP6 q11EdgeS002G027082P08AtanSeries
    q11EdgeS002G027082P08AtanDown_exact q11EdgeS002G027082P08AtanUp_exact q11EdgeS002G027082P08AtanH0_exact q11EdgeS002G027082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P08AtanDown = N3.frac (-22435569359) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G027082P08AtanUp = N3.frac (-89742277435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P08AtanH0 = N3.frac (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9719d783dcad58e4
  have hBridge7 : q11EdgeS002G027082P08AtanP6 = N3.frac (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_50e47e8bc8d2b7f0
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22435569359 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22435569358 rfl
  have hBridge11 : q11EdgeS002G027082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-22435569359 : Int) * (1216303406663680785717908075618589393802440079606293493554144438492409131053872120838038903012910109892993866141210739 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-27288459441790993054209743238927079174396409149448479087544426971700554454764068732578251014086418842936575951972695223070146301 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanH0) = N3.frac (-27288459441790993054209743238927079174396409149448479087544426971700554454764068732578251014086418842936575951972695223070146301) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G027082P08AtanDown) = N3.frac (22435569359) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22435569359) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22435569359 : Int) * (16264665795819071915794952932817156605529094506121229645183264898326898622741455203710292206407953719294093540300400422281281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (364907037563053720181826674146359784288513002684548697766876099892483217105877492947433734939022789918484652142443495369564568882868879 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G027082P08AtanDown) * q11EdgeS002G027082P08AtanP6) = N3.frac (364907037563053720181826674146359784288513002684548697766876099892483217105877492947433734939022789918484652142443495369564568882868879) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (364907037563053720181826674146359784288513002684548697766876099892483217105877492947433734939022789918484652142443495369564568882868879 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (364907037563053720181826674146359784288513002684548697766876099892483217105877492947433734939022789918484652142443495369564568882868879 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G027082P08AtanDown) * q11EdgeS002G027082P08AtanP6) / (13 : Rat)) = N3.frac (364907037563053720181826674146359784288513002684548697766876099892483217105877492947433734939022789918484652142443495369564568882868879) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-27288459441790993054209743238927079174396409149448479087544426971700554454764068732578251014086418842936575951972695223070146301 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (364907037563053720181826674146359784288513002684548697766876099892483217105877492947433734939022789918484652142443495369564568882868879 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanH0) - (((-q11EdgeS002G027082P08AtanDown) * q11EdgeS002G027082P08AtanP6) / (13 : Rat))) = N3.frac (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-27288459441790993054209743238927079174396409149448479087544426971700554454764068732578251014086418842936575951972695223070146301 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (364907037563053720181826674146359784288513002684548697766876099892483217105877492947433734939022789918484652142443495369564568882868879 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-26804150097308610079624664647770291158800685701308459392484534053641131402538493011400933959297400128801881582569558119844796139383932626573677799112063 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanH0) + (((-q11EdgeS002G027082P08AtanDown) * q11EdgeS002G027082P08AtanP6) / (13 : Rat))) = N3.frac (-26804150097308610079624664647770291158800685701308459392484534053641131402538493011400933959297400128801881582569558119844796139383932626573677799112063) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-89742277435 : Int) * 274877906944 - (-22435569359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G027082P08AtanUp - q11EdgeS002G027082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-26804150097308610079624664647770291158800685701308459392484534053641131402538493011400933959297400128801881582569558119844796139383932626573677799112063 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanH0) + (((-q11EdgeS002G027082P08AtanDown) * q11EdgeS002G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P08AtanUp - q11EdgeS002G027082P08AtanDown)) = N3.frac (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G027082P08AtanSeries.lo = N3.frac (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81b906c9dd8c3ce9
  have hBridge53 : q11EdgeS002G027082P08AtanSeries.hi = N3.frac (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60bd6df5f0537ad5
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanH0) - (((-q11EdgeS002G027082P08AtanDown) * q11EdgeS002G027082P08AtanP6) / (13 : Rat))) = q11EdgeS002G027082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G027082P08AtanDown * q11EdgeS002G027082P08AtanH0) + (((-q11EdgeS002G027082P08AtanDown) * q11EdgeS002G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P08AtanUp - q11EdgeS002G027082P08AtanDown)) = q11EdgeS002G027082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3e2b0e29bc2ea4a1 : q11EdgeS002G027082P08AtanShifted.lo = N3.frac (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94311210f29eeaf6 : q11EdgeS002G027082P08AtanShifted.hi = N3.frac (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanShifted_exact : atanS q11EdgeS002G027082P08AtanReduced = q11EdgeS002G027082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P08AtanReduced q11EdgeS002G027082P08AtanRatio q11EdgeS002G027082P08AtanIndex q11EdgeS002G027082P08AtanSeries q11EdgeS002G027082P08AtanShifted
    q11EdgeS002G027082P08AtanIndex_exact q11EdgeS002G027082P08AtanRatio_exact q11EdgeS002G027082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G027082P08AtanSeries.lo = N3.frac (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81b906c9dd8c3ce9
  have hBridge9 : q11EdgeS002G027082P08AtanSeries.hi = N3.frac (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60bd6df5f0537ad5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-26804150097308971337591852070953271167208090597494905020357191756851920609877386569785868778015418088199471215131577419650417158444348495496871839302273 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G027082P08AtanSeries.lo) = N3.frac (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-26804150097009268819410761905966457641760089913880255734499068983694802478907938526984312158554741606475925195729013682946471476663785736238949139185023 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G027082P08AtanSeries.hi) = N3.frac (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G027082P08AtanShifted.lo = N3.frac (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e2b0e29bc2ea4a1
  have hBridge21 : q11EdgeS002G027082P08AtanShifted.hi = N3.frac (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94311210f29eeaf6
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G027082P08AtanSeries.lo) = q11EdgeS002G027082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G027082P08AtanSeries.hi) = q11EdgeS002G027082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G027082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cf1cc0a7f9f17b39 : q11EdgeS002G027082P08AtanPositive.lo = N3.frac (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1189e8d0d0300545 : q11EdgeS002G027082P08AtanPositive.hi = N3.frac (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P08AtanPositive_exact : atanP q11EdgeS002G027082P08AtanMagnitude = q11EdgeS002G027082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P08AtanMagnitude q11EdgeS002G027082P08AtanReduced q11EdgeS002G027082P08AtanShifted q11EdgeS002G027082P08AtanPositive
    q11EdgeS002G027082P08AtanReduced_exact q11EdgeS002G027082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P08AtanMagnitude = N3.frac (5734188949985590958239) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (5734188949985590958239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4787974472435590958238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P08AtanShifted.lo = N3.frac (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e2b0e29bc2ea4a1
  have hBridge24 : q11EdgeS002G027082P08AtanShifted.hi = N3.frac (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94311210f29eeaf6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5133197822882628296310589126414297193838968933199156370062035732944705955639817706149179877428844832288114410870282856618274257490952349708910903061830872882733830321 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P08AtanShifted.hi) = N3.frac (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5133197822854046436832654426636367095818323262383586082083464019058102534335152744681948267599759577094918723144145120697749011737011834926250181969532923973039370063 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P08AtanShifted.lo) = N3.frac (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P08AtanPositive.lo = N3.frac (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cf1cc0a7f9f17b39
  have hBridge46 : q11EdgeS002G027082P08AtanPositive.hi = N3.frac (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1189e8d0d0300545
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P08AtanShifted.hi) = q11EdgeS002G027082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P08AtanShifted.lo) = q11EdgeS002G027082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P08AtanValue_exact : atanI q11EdgeS002G027082P08AtanArgument = q11EdgeS002G027082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P08AtanArgument q11EdgeS002G027082P08AtanMagnitude q11EdgeS002G027082P08AtanPositive q11EdgeS002G027082P08AtanValue
    q11EdgeS002G027082P08AtanMagnitude_exact q11EdgeS002G027082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P08AtanArgument = N3.frac (5734188949985590958239) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (5734188949985590958239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5734188949985590958239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P08AtanPositive.lo = N3.frac (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cf1cc0a7f9f17b39
  have hBridge10 : q11EdgeS002G027082P08AtanPositive.hi = N3.frac (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1189e8d0d0300545
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1547295724687 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27428071815549025232030040904494305446094947259897659726317647023082091689328574929097620971100501864044036948059661706054565352475217027038058597731092214739657293824 rfl
  have hInt13 : (44171281066098409460858267196064521820781456116403672673053389220823839336006862215955991861987378403111857333969038634099999381037914280673081496585181361156838731599 : Int) * 1099511627776 < ((1547295724687 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3960134311456302906939612491941671393736660627679042392086532719401138215835787204455769299545702564727035398450106447589509215487626904127530906268907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P08AtanPositive.lo) = N3.frac (1547295724687) 1099511627776 := root129_rdn_cert (1547295724687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1547295724689 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27465952700551060458887399974199387506127723854040865461947041290363986970011460470169230378445367623750497839476542295088134033958865876192675991025933702531280535551 rfl
  have hInt17 : (44171281066126991320493142926477478559496950054201422845231118974148326267903548076135639621342285468972819973048407392164379988524403636223962590517293529722361139377 : Int) * 1099511627776 ≤ (1547295724689 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3922253426454267680082253422236589333703884033535836656457138452119242935152901663384159892200836805020574507033225858555940534003978054972913512974066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS002G027082P08AtanPositive.hi) = N3.frac (1547295724689) 1099511627776 := root129_rup_cert (1547295724689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P08AtanValue.lo = N3.frac (1547295724687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082P08AtanValue.hi = N3.frac (1547295724689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1547295724687 : Int) * 1099511627776 = (1547295724687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P08AtanPositive.lo) = q11EdgeS002G027082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1547295724689 : Int) * 1099511627776 = (1547295724689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P08AtanPositive.hi) = q11EdgeS002G027082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P08 : EV := ⟨⟨((-781690266289 : Rat) / 1099511627776), ((-781690266261 : Rat) / 1099511627776)⟩, ⟨((315856694393 : Rat) / 2199023255552), ((39482086805 : Rat) / 274877906944)⟩, ⟨((1547295724687 : Rat) / 1099511627776), ((1547295724689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082P08AtU_exact : edge q11EdgeS002G027082P08U q11EdgeS002G027082Y = q11EdgeS002G027082P08 := by
  refine q11Edge082_exact q11EdgeS002G027082P08U q11EdgeS002G027082Y q11EdgeS002G027082P08LogArgument q11EdgeS002G027082P08AtanArgument q11EdgeS002G027082P08LogValue q11EdgeS002G027082P08AtanValue q11EdgeS002G027082P08
    q11EdgeS002G027082P08LogArgument_exact q11EdgeS002G027082P08AtanArgument_exact q11EdgeS002G027082P08LogValue_exact q11EdgeS002G027082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P08U = N3.frac (5734188949985590958239) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (5734188949985590958239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5734188949985590958239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P08LogValue.lo = N3.frac (315856694393) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082P08LogValue.hi = N3.frac (39482086805) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315856694393 : Int) * (2199023255552 : Int) = (315856694393 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.lo) = N3.frac (315856694393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39482086805 : Int) * (274877906944 : Int) = (39482086805 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.hi) = N3.frac (39482086805) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P08AtanValue.lo = N3.frac (1547295724687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082P08AtanValue.hi = N3.frac (1547295724689) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315856694393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883166561159 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1883166561159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (381731167049377115277193379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5734188949985590958239 : Int) * (-1883166561159 : Int) * (381731167049377115277193379840000 : Int) = (-372359754688975943704391076153069 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.lo) - (1 : Rat))) = N3.frac (-372359754688975943704391076153069) (381731167049377115277193379840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1547295724687 : Int) * (8648596753462450267998912512 : Int) = (2287615024609466159807578125 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.lo) = N3.frac (2287615024609466159807578125) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (381731167049377115277193379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-372359754688975943704391076153069 : Int) * 8648596753462450267998912512 + (2287615024609466159807578125 : Int) * 381731167049377115277193379840000) * (11070203844431936343038608015360000 : Int) = (-7870285654480185682873641208439001 : Int) * 381731167049377115277193379840000 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.lo)) = N3.frac (-7870285654480185682873641208439001) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39482086805 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235395820139 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.hi) - (1 : Rat)) = N3.frac (-235395820139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5734188949985590958239 : Int) * (-235395820139 : Int) * (1383775480553992042879826001920000 : Int) = (-1349804110713849435847252304175221 : Int) * 5034145872028573805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1349804110713849435847252304175221) (1383775480553992042879826001920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1547295724689 : Int) * (8648596753462450267998912512 : Int) = (2287615024612423080049921875 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.hi) = N3.frac (2287615024612423080049921875) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1349804110713849435847252304175221 : Int) * 8648596753462450267998912512 + (2287615024612423080049921875 : Int) * 1383775480553992042879826001920000) * (1383775480553992042879826001920000 : Int) = (-983785706775861743039264804175221 : Int) * 1383775480553992042879826001920000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.hi)) = N3.frac (-983785706775861743039264804175221) (1383775480553992042879826001920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-781690266289 : Int) * 11070203844431936343038608015360000 ≤ (-7870285654480185682873641208439001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7901382610618980519690504685748224 rfl
  have hInt80 : (-7870285654480185682873641208439001 : Int) * 1099511627776 < ((-781690266289 : Int)+1) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3168821233812955823348103329611775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.lo))) = N3.frac (-781690266289) 1099511627776 := root129_rdn_cert (-781690266289 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1383775480553992042879826001920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-781690266261 : Int)-1) * 1383775480553992042879826001920000 < (-983785706775861743039264804175221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186665391533826388072600388501503 rfl
  have hInt84 : (-983785706775861743039264804175221 : Int) * 1099511627776 ≤ (-781690266261 : Int) * 1383775480553992042879826001920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197110089020165654807225613418496 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.hi))) = N3.frac (-781690266261) 1099511627776 := root129_rup_cert (-781690266261 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P08.g.lo = N3.frac (-781690266289) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-781690266289 : Int) * 1099511627776 = (-781690266289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.lo))) = q11EdgeS002G027082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P08.g.hi = N3.frac (-781690266261) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-781690266261 : Int) * 1099511627776 = (-781690266261 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P08AtanValue.hi))) = q11EdgeS002G027082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P08.l.lo = N3.frac (315856694393) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315856694393 : Int) * 2199023255552 = (315856694393 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.lo) = q11EdgeS002G027082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P08.l.hi = N3.frac (39482086805) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39482086805 : Int) * 274877906944 = (39482086805 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P08LogValue.hi) = q11EdgeS002G027082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P08.a.lo = N3.frac (1547295724687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1547295724687 : Int) * 1099511627776 = (1547295724687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082P08AtanValue.lo = q11EdgeS002G027082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P08.a.hi = N3.frac (1547295724689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1547295724689 : Int) * 1099511627776 = (1547295724689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082P08AtanValue.hi = q11EdgeS002G027082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P08_exact : edge (q11EdgeS002G027082X - pinnedEdge 8) q11EdgeS002G027082Y = q11EdgeS002G027082P08 := by
  rw [q11EdgeS002G027082P08U_exact]
  exact q11EdgeS002G027082P08AtU_exact

end Li2Lean.P0.Q11Data
end
