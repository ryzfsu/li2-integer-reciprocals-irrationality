/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082P04U : Rat := ((2063787509429578264411 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082P04LogArgument : Rat := ((4308098260605464032548804569652367029176921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082P04AtanArgument : Rat := ((2063787509429578264411 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082P04U_exact : q11EdgeS002G020082X - pinnedEdge 4 = q11EdgeS002G020082P04U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (24 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (2063787509429578264411 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 4) = N3.frac (2063787509429578264411) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P04U = N3.frac (2063787509429578264411) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2063787509429578264411 : Int) * 1257456665819175445000 = (2063787509429578264411 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 4) = q11EdgeS002G020082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P04LogArgument_exact : q11EdgeS002G020082P04U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P04LogArgument := by
  have hBridge1 : q11EdgeS002G020082P04U = N3.frac (2063787509429578264411) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2063787509429578264411 : Int) * (2063787509429578264411 : Int) * (1581197266413077471910230259690948025000000 : Int) = (4259218884077541593643179569652367029176921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082P04U * q11EdgeS002G020082P04U) = N3.frac (4259218884077541593643179569652367029176921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04U ^ 2) = (q11EdgeS002G020082P04U * q11EdgeS002G020082P04U) := pow_two q11EdgeS002G020082P04U
  have hBridge8 : (q11EdgeS002G020082P04U ^ 2) = N3.frac (4259218884077541593643179569652367029176921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4259218884077541593643179569652367029176921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (4308098260605464032548804569652367029176921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P04U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (4308098260605464032548804569652367029176921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P04LogArgument = N3.frac (4308098260605464032548804569652367029176921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4308098260605464032548804569652367029176921 : Int) * 1581197266413077471910230259690948025000000 = (4308098260605464032548804569652367029176921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082P04U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P04AtanArgument_exact : q11EdgeS002G020082P04U / q11EdgeS002G020082Y = q11EdgeS002G020082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P04U = N3.frac (2063787509429578264411) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2063787509429578264411 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (2063787509429578264411 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P04U / q11EdgeS002G020082Y) = N3.frac (2063787509429578264411) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P04AtanArgument = N3.frac (2063787509429578264411) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2063787509429578264411 : Int) * 221086807675000000000 = (2063787509429578264411 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P04U / q11EdgeS002G020082Y) = q11EdgeS002G020082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P04LogK : Int := 2
def q11EdgeS002G020082P04LogDown : Rat := ((748926815103 : Rat) / 1099511627776)
def q11EdgeS002G020082P04LogUp : Rat := ((5850990743 : Rat) / 8589934592)
def q11EdgeS002G020082P04LogY : Rat := ((-350584812673 : Rat) / 1848438442879)
theorem q11EdgeS002G020082P04LogK_exact : logRed q11EdgeS002G020082P04LogArgument = q11EdgeS002G020082P04LogK := by
  have hBridge1 : q11EdgeS002G020082P04LogArgument = N3.frac (4308098260605464032548804569652367029176921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (737415902655279184573977772670100329381481 : Int) * 4308098260605464032548804569652367029176921 + (-2009148532604459008990125448813581919316018 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P04LogArgument.num = (4308098260605464032548804569652367029176921 : Int) ∧ q11EdgeS002G020082P04LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (737415902655279184573977772670100329381481) (-2009148532604459008990125448813581919316018) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4308098260605464032548804569652367029176921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4308098260605464032548804569652367029176921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4308098260605464032548804569652367029176921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3162394532826154943820460519381896050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4308098260605464032548804569652367029176921 : Int) * 1 * (3162394532826154943820460519381896050000000 : Int) = (4308098260605464032548804569652367029176921 : Int) * 1581197266413077471910230259690948025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P04LogArgument / pow2z (1 : Int)) = N3.frac (4308098260605464032548804569652367029176921) (3162394532826154943820460519381896050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3162394532826154943820460519381896050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3162394532826154943820460519381896049999999 rfl
  have hInt41 : (4 : Int) * 3162394532826154943820460519381896050000000 < (4308098260605464032548804569652367029176921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274716650511772322364571631429516887530762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4308098260605464032548804569652367029176921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G020082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G020082P04LogDown_exact : rdn (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK) = q11EdgeS002G020082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogArgument = N3.frac (4308098260605464032548804569652367029176921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4308098260605464032548804569652367029176921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (4308098260605464032548804569652367029176921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK) = N3.frac (4308098260605464032548804569652367029176921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6324789065652309887640921038763792100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748926815103 : Int) * 6324789065652309887640921038763792100000000 ≤ (4308098260605464032548804569652367029176921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4398441446382886508020933877607901757696 rfl
  have hInt18 : (4308098260605464032548804569652367029176921 : Int) * 1099511627776 < ((748926815103 : Int)+1) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6320390624205927001132900104886184198242303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK)) = N3.frac (748926815103) 1099511627776 := root129_rdn_cert (748926815103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P04LogDown = N3.frac (748926815103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748926815103 : Int) * 1099511627776 = (748926815103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK)) = q11EdgeS002G020082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P04LogUp_exact : rup (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK) = q11EdgeS002G020082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogArgument = N3.frac (4308098260605464032548804569652367029176921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4308098260605464032548804569652367029176921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (4308098260605464032548804569652367029176921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK) = N3.frac (4308098260605464032548804569652367029176921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6324789065652309887640921038763792100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748926815104 : Int)-1) * 6324789065652309887640921038763792100000000 < (4308098260605464032548804569652367029176921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4398441446382886508020933877607901757695 rfl
  have hInt18 : (4308098260605464032548804569652367029176921 : Int) * 1099511627776 ≤ (748926815104 : Int) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6320390624205927001132900104886184198242304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK)) = N3.frac (748926815104) 1099511627776 := root129_rup_cert (748926815104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P04LogUp = N3.frac (5850990743) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748926815104 : Int) * 8589934592 = (5850990743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P04LogArgument / pow2z q11EdgeS002G020082P04LogK)) = q11EdgeS002G020082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P04LogY_exact : logCoordinate q11EdgeS002G020082P04LogDown = q11EdgeS002G020082P04LogY := by
  have hBridge1 : q11EdgeS002G020082P04LogDown = N3.frac (748926815103) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748926815103 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-350584812673 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P04LogDown - (1 : Rat)) = N3.frac (-350584812673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((748926815103 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1848438442879 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P04LogDown + (1 : Rat)) = N3.frac (1848438442879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-350584812673 : Int) * 1099511627776 * (1848438442879 : Int) = (-350584812673 : Int) * 1099511627776 * (1848438442879 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P04LogDown - (1 : Rat)) / (q11EdgeS002G020082P04LogDown + (1 : Rat))) = N3.frac (-350584812673) (1848438442879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P04LogDown = ((q11EdgeS002G020082P04LogDown - (1 : Rat)) / (q11EdgeS002G020082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P04LogDown = N3.frac (-350584812673) (1848438442879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt23 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-350584812673 : Int) * 1848438442879 = (-350584812673 : Int) * 1848438442879 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P04LogDown = q11EdgeS002G020082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P04LogH0 : Rat := ((233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844 : Rat) / 230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495)
def q11EdgeS002G020082P04LogH1 : Rat := ((22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981 : Rat) / 67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695)
def q11EdgeS002G020082P04LogH2 : Rat := ((4053186823765115565232659100666637195412481228020841820102689342028457510304 : Rat) / 19744000437955456952650137931316754408117920781231947237885423265648229766895)
def q11EdgeS002G020082P04LogH3 : Rat := ((169859216866142400229499837944959229925301490479065 : Rat) / 1155726744400061337470490570159409658056575236421219)
def q11EdgeS002G020082P04LogH4 : Rat := ((38690158846135026116539412 : Rat) / 338255743034181272435055459)
def q11EdgeS002G020082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P04LogP1 : Rat := ((122909710876962501404929 : Rat) / 3416724677112942145808641)
def q11EdgeS002G020082P04LogP2 : Rat := ((15106797027858514226172060791570098298825495041 : Rat) / 11674007519192538762328187577367774323803790266881)
def q11EdgeS002G020082P04LogP3 : Rat := ((1856772054971046414337031925615901621769114461319287937763566422457089 : Rat) / 39886869571627185762929571578417685672965496527741307551283683364945918721)
def q11EdgeS002G020082P04LogP4 : Rat := ((228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681 : Rat) / 136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161)
def q11EdgeS002G020082P04LogP5 : Rat := ((28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649 : Rat) / 465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201)
def q11EdgeS002G020082P04LogP6 : Rat := ((3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921 : Rat) / 1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841)
theorem q11EdgeS002G020082P04LogH6_exact : hsum (q11EdgeS002G020082P04LogY ^ 2) 6 0 = q11EdgeS002G020082P04LogH6 := by
  have hBridge1 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt2 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge6 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge8 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P04LogH5_exact : hsum (q11EdgeS002G020082P04LogY ^ 2) 5 1 = q11EdgeS002G020082P04LogH5 := by
  have hBridge1 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt2 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge6 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge8 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122909710876962501404929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3416724677112942145808641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH6)) = q11EdgeS002G020082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 5 0 q11EdgeS002G020082P04LogH6 q11EdgeS002G020082P04LogH5 q11EdgeS002G020082P04LogH6_exact hBridge32
theorem q11EdgeS002G020082P04LogH4_exact : hsum (q11EdgeS002G020082P04LogY ^ 2) 4 2 = q11EdgeS002G020082P04LogH4 := by
  have hBridge1 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt2 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge6 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge8 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogH4 = N3.frac (38690158846135026116539412) (338255743034181272435055459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37583971448242363603895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122909710876962501404929 : Int) * (1 : Int) * (37583971448242363603895051 : Int) = (122909710876962501404929 : Int) * 3416724677112942145808641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH5) = N3.frac (122909710876962501404929) (37583971448242363603895051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37583971448242363603895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338255743034181272435055459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37583971448242363603895051 + (122909710876962501404929 : Int) * 9) * (338255743034181272435055459 : Int) = (38690158846135026116539412 : Int) * 9 * 37583971448242363603895051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH5)) = N3.frac (38690158846135026116539412) (338255743034181272435055459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338255743034181272435055459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338255743034181272435055459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38690158846135026116539412 : Int) * 338255743034181272435055459 = (38690158846135026116539412 : Int) * 338255743034181272435055459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH5)) = q11EdgeS002G020082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 4 1 q11EdgeS002G020082P04LogH5 q11EdgeS002G020082P04LogH4 q11EdgeS002G020082P04LogH5_exact hBridge32
theorem q11EdgeS002G020082P04LogH3_exact : hsum (q11EdgeS002G020082P04LogY ^ 2) 3 3 = q11EdgeS002G020082P04LogH3 := by
  have hBridge1 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt2 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge6 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge8 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogH3 = N3.frac (169859216866142400229499837944959229925301490479065) (1155726744400061337470490570159409658056575236421219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P04LogH4 = N3.frac (38690158846135026116539412) (338255743034181272435055459) := rfl
  have hInt19 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338255743034181272435055459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1155726744400061337470490570159409658056575236421219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122909710876962501404929 : Int) * (38690158846135026116539412 : Int) * (1155726744400061337470490570159409658056575236421219 : Int) = (4755396237562209162286899350757850202933599561748 : Int) * 3416724677112942145808641 * 338255743034181272435055459 := rfl
  have hBridge23 : ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH4) = N3.frac (4755396237562209162286899350757850202933599561748) (1155726744400061337470490570159409658056575236421219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1155726744400061337470490570159409658056575236421219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1155726744400061337470490570159409658056575236421219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1155726744400061337470490570159409658056575236421219 + (4755396237562209162286899350757850202933599561748 : Int) * 7) * (1155726744400061337470490570159409658056575236421219 : Int) = (169859216866142400229499837944959229925301490479065 : Int) * 7 * 1155726744400061337470490570159409658056575236421219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH4)) = N3.frac (169859216866142400229499837944959229925301490479065) (1155726744400061337470490570159409658056575236421219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1155726744400061337470490570159409658056575236421219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1155726744400061337470490570159409658056575236421219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169859216866142400229499837944959229925301490479065 : Int) * 1155726744400061337470490570159409658056575236421219 = (169859216866142400229499837944959229925301490479065 : Int) * 1155726744400061337470490570159409658056575236421219 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH4)) = q11EdgeS002G020082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 3 2 q11EdgeS002G020082P04LogH4 q11EdgeS002G020082P04LogH3 q11EdgeS002G020082P04LogH4_exact hBridge32
theorem q11EdgeS002G020082P04LogH2_exact : hsum (q11EdgeS002G020082P04LogY ^ 2) 2 4 = q11EdgeS002G020082P04LogH2 := by
  have hBridge1 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt2 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge6 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge8 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogH2 = N3.frac (4053186823765115565232659100666637195412481228020841820102689342028457510304) (19744000437955456952650137931316754408117920781231947237885423265648229766895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P04LogH3 = N3.frac (169859216866142400229499837944959229925301490479065) (1155726744400061337470490570159409658056575236421219) := rfl
  have hInt19 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1155726744400061337470490570159409658056575236421219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3948800087591091390530027586263350881623584156246389447577084653129645953379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122909710876962501404929 : Int) * (169859216866142400229499837944959229925301490479065 : Int) * (3948800087591091390530027586263350881623584156246389447577084653129645953379 : Int) = (20877347234804834940526302880657262757779414354890474505120937779762311385 : Int) * 3416724677112942145808641 * 1155726744400061337470490570159409658056575236421219 := rfl
  have hBridge23 : ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH3) = N3.frac (20877347234804834940526302880657262757779414354890474505120937779762311385) (3948800087591091390530027586263350881623584156246389447577084653129645953379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3948800087591091390530027586263350881623584156246389447577084653129645953379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19744000437955456952650137931316754408117920781231947237885423265648229766895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3948800087591091390530027586263350881623584156246389447577084653129645953379 + (20877347234804834940526302880657262757779414354890474505120937779762311385 : Int) * 5) * (19744000437955456952650137931316754408117920781231947237885423265648229766895 : Int) = (4053186823765115565232659100666637195412481228020841820102689342028457510304 : Int) * 5 * 3948800087591091390530027586263350881623584156246389447577084653129645953379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH3)) = N3.frac (4053186823765115565232659100666637195412481228020841820102689342028457510304) (19744000437955456952650137931316754408117920781231947237885423265648229766895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19744000437955456952650137931316754408117920781231947237885423265648229766895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19744000437955456952650137931316754408117920781231947237885423265648229766895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4053186823765115565232659100666637195412481228020841820102689342028457510304 : Int) * 19744000437955456952650137931316754408117920781231947237885423265648229766895 = (4053186823765115565232659100666637195412481228020841820102689342028457510304 : Int) * 19744000437955456952650137931316754408117920781231947237885423265648229766895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH3)) = q11EdgeS002G020082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 2 3 q11EdgeS002G020082P04LogH3 q11EdgeS002G020082P04LogH2 q11EdgeS002G020082P04LogH3_exact hBridge32
theorem q11EdgeS002G020082P04LogH1_exact : hsum (q11EdgeS002G020082P04LogY ^ 2) 1 5 = q11EdgeS002G020082P04LogH1 := by
  have hBridge1 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt2 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge6 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge8 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogH1 = N3.frac (22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981) (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P04LogH2 = N3.frac (4053186823765115565232659100666637195412481228020841820102689342028457510304) (19744000437955456952650137931316754408117920781231947237885423265648229766895) := rfl
  have hInt19 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19744000437955456952650137931316754408117920781231947237885423265648229766895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122909710876962501404929 : Int) * (4053186823765115565232659100666637195412481228020841820102689342028457510304 : Int) * (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) = (498176020639284317869787082592643036878481737238881539306583051112706503922469055826670381493888416 : Int) * 3416724677112942145808641 * 19744000437955456952650137931316754408117920781231947237885423265648229766895 := rfl
  have hBridge23 : ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH2) = N3.frac (498176020639284317869787082592643036878481737238881539306583051112706503922469055826670381493888416) (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 + (498176020639284317869787082592643036878481737238881539306583051112706503922469055826670381493888416 : Int) * 3) * (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) = (22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981 : Int) * 3 * 67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH2)) = N3.frac (22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981) (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981 : Int) * 67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 = (22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981 : Int) * 67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH2)) = q11EdgeS002G020082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 1 4 q11EdgeS002G020082P04LogH2 q11EdgeS002G020082P04LogH1 q11EdgeS002G020082P04LogH2_exact hBridge32
theorem q11EdgeS002G020082P04LogH0_exact : hsum (q11EdgeS002G020082P04LogY ^ 2) 0 6 = q11EdgeS002G020082P04LogH0 := by
  have hBridge1 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt2 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge6 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge8 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P04LogH0 = N3.frac (233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844) (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P04LogH1 = N3.frac (22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981) (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695) := rfl
  have hInt19 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122909710876962501404929 : Int) * (22984780527736333308949915015332607892852403791697304064557386521899380190643211258559344200396134981 : Int) * (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) = (2825052729234510309313333380561245255697517324652217684830151478144470248237431498520785478655395874251981921393554022721349 : Int) * 3416724677112942145808641 * 67459813521291146973240383798219894567921766163375267575752410412360021060162226608198021456706739695 := rfl
  have hBridge23 : ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH1) = N3.frac (2825052729234510309313333380561245255697517324652217684830151478144470248237431498520785478655395874251981921393554022721349) (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 + (2825052729234510309313333380561245255697517324652217684830151478144470248237431498520785478655395874251981921393554022721349 : Int) * 1) * (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) = (233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844 : Int) * 1 * 230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH1)) = N3.frac (233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844) (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844 : Int) * 230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 = (233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844 : Int) * 230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P04LogY ^ 2) * q11EdgeS002G020082P04LogH1)) = q11EdgeS002G020082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 0 5 q11EdgeS002G020082P04LogH1 q11EdgeS002G020082P04LogH0 q11EdgeS002G020082P04LogH1_exact hBridge32
theorem q11EdgeS002G020082P04LogP0_exact : (q11EdgeS002G020082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P04LogP0 := by
  have hBridge1 : q11EdgeS002G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P04LogP1_exact : (q11EdgeS002G020082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P04LogP1 := by
  have hBridge1 : q11EdgeS002G020082P04LogP1 = N3.frac (122909710876962501404929) (3416724677112942145808641) := rfl
  have hBridge2 : q11EdgeS002G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt4 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge8 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge10 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122909710876962501404929 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1 * 3416724677112942145808641 := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogP0 * (q11EdgeS002G020082P04LogY ^ 2)) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122909710876962501404929 : Int) * 3416724677112942145808641 = (122909710876962501404929 : Int) * 3416724677112942145808641 := rfl
  have hBridge19 : (q11EdgeS002G020082P04LogP0 * (q11EdgeS002G020082P04LogY ^ 2)) = q11EdgeS002G020082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 0 q11EdgeS002G020082P04LogP0 q11EdgeS002G020082P04LogP1 q11EdgeS002G020082P04LogP0_exact hBridge19
theorem q11EdgeS002G020082P04LogP2_exact : (q11EdgeS002G020082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P04LogP2 := by
  have hBridge1 : q11EdgeS002G020082P04LogP2 = N3.frac (15106797027858514226172060791570098298825495041) (11674007519192538762328187577367774323803790266881) := rfl
  have hBridge2 : q11EdgeS002G020082P04LogP1 = N3.frac (122909710876962501404929) (3416724677112942145808641) := rfl
  have hBridge3 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt4 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge8 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge10 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge9.trans hBridge8
  have hInt11 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11674007519192538762328187577367774323803790266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122909710876962501404929 : Int) * (122909710876962501404929 : Int) * (11674007519192538762328187577367774323803790266881 : Int) = (15106797027858514226172060791570098298825495041 : Int) * 3416724677112942145808641 * 3416724677112942145808641 := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogP1 * (q11EdgeS002G020082P04LogY ^ 2)) = N3.frac (15106797027858514226172060791570098298825495041) (11674007519192538762328187577367774323803790266881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11674007519192538762328187577367774323803790266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11674007519192538762328187577367774323803790266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15106797027858514226172060791570098298825495041 : Int) * 11674007519192538762328187577367774323803790266881 = (15106797027858514226172060791570098298825495041 : Int) * 11674007519192538762328187577367774323803790266881 := rfl
  have hBridge19 : (q11EdgeS002G020082P04LogP1 * (q11EdgeS002G020082P04LogY ^ 2)) = q11EdgeS002G020082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 1 q11EdgeS002G020082P04LogP1 q11EdgeS002G020082P04LogP2 q11EdgeS002G020082P04LogP1_exact hBridge19
theorem q11EdgeS002G020082P04LogP3_exact : (q11EdgeS002G020082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P04LogP3 := by
  have hBridge1 : q11EdgeS002G020082P04LogP3 = N3.frac (1856772054971046414337031925615901621769114461319287937763566422457089) (39886869571627185762929571578417685672965496527741307551283683364945918721) := rfl
  have hBridge2 : q11EdgeS002G020082P04LogP2 = N3.frac (15106797027858514226172060791570098298825495041) (11674007519192538762328187577367774323803790266881) := rfl
  have hBridge3 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt4 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge8 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge10 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge9.trans hBridge8
  have hInt11 : (11674007519192538762328187577367774323803790266881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39886869571627185762929571578417685672965496527741307551283683364945918721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15106797027858514226172060791570098298825495041 : Int) * (122909710876962501404929 : Int) * (39886869571627185762929571578417685672965496527741307551283683364945918721 : Int) = (1856772054971046414337031925615901621769114461319287937763566422457089 : Int) * 11674007519192538762328187577367774323803790266881 * 3416724677112942145808641 := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogP2 * (q11EdgeS002G020082P04LogY ^ 2)) = N3.frac (1856772054971046414337031925615901621769114461319287937763566422457089) (39886869571627185762929571578417685672965496527741307551283683364945918721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39886869571627185762929571578417685672965496527741307551283683364945918721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39886869571627185762929571578417685672965496527741307551283683364945918721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1856772054971046414337031925615901621769114461319287937763566422457089 : Int) * 39886869571627185762929571578417685672965496527741307551283683364945918721 = (1856772054971046414337031925615901621769114461319287937763566422457089 : Int) * 39886869571627185762929571578417685672965496527741307551283683364945918721 := rfl
  have hBridge19 : (q11EdgeS002G020082P04LogP2 * (q11EdgeS002G020082P04LogY ^ 2)) = q11EdgeS002G020082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 2 q11EdgeS002G020082P04LogP2 q11EdgeS002G020082P04LogP3 q11EdgeS002G020082P04LogP2_exact hBridge19
theorem q11EdgeS002G020082P04LogP4_exact : (q11EdgeS002G020082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P04LogP4 := by
  have hBridge1 : q11EdgeS002G020082P04LogP4 = N3.frac (228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681) (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161) := rfl
  have hBridge2 : q11EdgeS002G020082P04LogP3 = N3.frac (1856772054971046414337031925615901621769114461319287937763566422457089) (39886869571627185762929571578417685672965496527741307551283683364945918721) := rfl
  have hBridge3 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt4 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge8 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge10 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge9.trans hBridge8
  have hInt11 : (39886869571627185762929571578417685672965496527741307551283683364945918721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1856772054971046414337031925615901621769114461319287937763566422457089 : Int) * (122909710876962501404929 : Int) * (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 : Int) = (228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681 : Int) * 39886869571627185762929571578417685672965496527741307551283683364945918721 * 3416724677112942145808641 := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogP3 * (q11EdgeS002G020082P04LogY ^ 2)) = N3.frac (228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681) (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681 : Int) * 136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 = (228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681 : Int) * 136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 := rfl
  have hBridge19 : (q11EdgeS002G020082P04LogP3 * (q11EdgeS002G020082P04LogY ^ 2)) = q11EdgeS002G020082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 3 q11EdgeS002G020082P04LogP3 q11EdgeS002G020082P04LogP4 q11EdgeS002G020082P04LogP3_exact hBridge19
theorem q11EdgeS002G020082P04LogP5_exact : (q11EdgeS002G020082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P04LogP5 := by
  have hBridge1 : q11EdgeS002G020082P04LogP5 = N3.frac (28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649) (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201) := rfl
  have hBridge2 : q11EdgeS002G020082P04LogP4 = N3.frac (228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681) (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161) := rfl
  have hBridge3 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt4 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge8 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge10 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge9.trans hBridge8
  have hInt11 : (136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (228215316440914839048883633789648667636218597601879988192194256697765798302444522498715591681 : Int) * (122909710876962501404929 : Int) * (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 : Int) = (28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649 : Int) * 136282451558163933279273502622666453672569224572475288031823051338101052646792376986258629205468161 * 3416724677112942145808641 := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogP4 * (q11EdgeS002G020082P04LogY ^ 2)) = N3.frac (28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649) (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649 : Int) * 465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 = (28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649 : Int) * 465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 := rfl
  have hBridge19 : (q11EdgeS002G020082P04LogP4 * (q11EdgeS002G020082P04LogY ^ 2)) = q11EdgeS002G020082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 4 q11EdgeS002G020082P04LogP4 q11EdgeS002G020082P04LogP5 q11EdgeS002G020082P04LogP4_exact hBridge19
theorem q11EdgeS002G020082P04LogP6_exact : (q11EdgeS002G020082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P04LogP6 := by
  have hBridge1 : q11EdgeS002G020082P04LogP6 = N3.frac (3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921) (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841) := rfl
  have hBridge2 : q11EdgeS002G020082P04LogP5 = N3.frac (28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649) (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201) := rfl
  have hBridge3 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hInt4 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge8 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge10 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge9.trans hBridge8
  have hInt11 : (465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28049878561447349767137059104256576348417817756238429676429657609596757687457672313348518551025075129146960004795649 : Int) * (122909710876962501404929 : Int) * (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 : Int) = (3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921 : Int) * 465639615296227844161716513839731966401896626919149811239454698121645649965883356514216780050347488652279381011884324179201 * 3416724677112942145808641 := rfl
  have hBridge15 : (q11EdgeS002G020082P04LogP5 * (q11EdgeS002G020082P04LogY ^ 2)) = N3.frac (3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921) (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921 : Int) * 1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 = (3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921 : Int) * 1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 := rfl
  have hBridge19 : (q11EdgeS002G020082P04LogP5 * (q11EdgeS002G020082P04LogY ^ 2)) = q11EdgeS002G020082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04LogY ^ 2) 5 q11EdgeS002G020082P04LogP5 q11EdgeS002G020082P04LogP6 q11EdgeS002G020082P04LogP5_exact hBridge19
def q11EdgeS002G020082P04LogPositive : QI := ⟨((1102056165393 : Rat) / 1099511627776), ((551028083635 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P04LogPositive_exact : logPos q11EdgeS002G020082P04LogArgument q11EdgeS002G020082P04LogK = q11EdgeS002G020082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P04LogArgument q11EdgeS002G020082P04LogK q11EdgeS002G020082P04LogDown q11EdgeS002G020082P04LogUp q11EdgeS002G020082P04LogY q11EdgeS002G020082P04LogH0 q11EdgeS002G020082P04LogP6 q11EdgeS002G020082P04LogPositive
    q11EdgeS002G020082P04LogDown_exact q11EdgeS002G020082P04LogUp_exact q11EdgeS002G020082P04LogY_exact q11EdgeS002G020082P04LogH0_exact q11EdgeS002G020082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P04LogDown = N3.frac (748926815103) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082P04LogUp = N3.frac (5850990743) (8589934592) := rfl
  have hBridge6 : q11EdgeS002G020082P04LogY = N3.frac (-350584812673) (1848438442879) := rfl
  have hBridge7 : q11EdgeS002G020082P04LogH0 = N3.frac (233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844) (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495) := rfl
  have hBridge8 : q11EdgeS002G020082P04LogP6 = N3.frac (3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921) (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (748926815103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748926815102 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1848438442879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848438442878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-350584812673 : Int) * 1 < (0 : Int) * 1848438442879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350584812672 rfl
  have hBridge16 : q11EdgeS002G020082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082P04LogY) = N3.frac (350584812673) (1848438442879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-350584812673) (1848438442879))
  have hInt18 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-350584812673 : Int) * (233316662300867293169363007731228568624636347649631374248360227048359066981349692973058091603577402757130275522276294491425844 : Int) * (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 : Int) = (-81797278346239161141213702528188618463414059193492919178364926377172711209697541695665635480787057922264391359034111942825111323410921012 : Int) * 1848438442879 * 230491609571632782860049674350667323368938830324979156563530075570214596733112261474537306124922006882878293600882740468704495 := rfl
  have hBridge22 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0) = N3.frac (-81797278346239161141213702528188618463414059193492919178364926377172711209697541695665635480787057922264391359034111942825111323410921012) (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-81797278346239161141213702528188618463414059193492919178364926377172711209697541695665635480787057922264391359034111942825111323410921012 : Int) * (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 : Int) = (-163594556692478322282427405056377236926828118386985838356729852754345422419395083391331270961574115844528782718068223885650222646821842024 : Int) * 1 * 426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) = N3.frac (-163594556692478322282427405056377236926828118386985838356729852754345422419395083391331270961574115844528782718068223885650222646821842024) (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2940795995205300572576865256988520935156107906277311216722465289218317347098018287681650295781253916666545513681687502440905507024714175929371471217159224186239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350584812673 : Int) * (3447602464121402607498742772375632420287602085485564139046903219765075082638332190588957681213232492175413668888680517174703708740046353921 : Int) * (2940795995205300572576865256988520935156107906277311216722465289218317347098018287681650295781253916666545513681687502440905507024714175929371471217159224186239 : Int) = (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833 : Int) * 1848438442879 * 1590962364223998677486913258795731202756851222776094478077446434642069584834807889486564876864080816332112658002035036694566163848582477114738275841 := rfl
  have hBridge32 : ((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) = N3.frac (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833) (2940795995205300572576865256988520935156107906277311216722465289218317347098018287681650295781253916666545513681687502440905507024714175929371471217159224186239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1848438442879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-350584812673 : Int) * (-350584812673 : Int) * (3416724677112942145808641 : Int) = (122909710876962501404929 : Int) * 1848438442879 * 1848438442879 := rfl
  have hBridge37 : (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) = N3.frac (122909710876962501404929) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082P04LogY ^ 2) = (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogY) := pow_two q11EdgeS002G020082P04LogY
  have hBridge39 : (q11EdgeS002G020082P04LogY ^ 2) = N3.frac (122909710876962501404929) (3416724677112942145808641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3416724677112942145808641 - (122909710876962501404929 : Int) * 1) * (3416724677112942145808641 : Int) = (3293814966235979644403712 : Int) * 1 * 3416724677112942145808641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2)) = N3.frac (3293814966235979644403712) (3416724677112942145808641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2940795995205300572576865256988520935156107906277311216722465289218317347098018287681650295781253916666545513681687502440905507024714175929371471217159224186239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3416724677112942145808641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2835006849260936076517449690576065099003404646824859304566141474063876650348119189107672562093075774548344954021996353320740043024254984630442001293206458728448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3293814966235979644403712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833 : Int) * 3416724677112942145808641 * (2835006849260936076517449690576065099003404646824859304566141474063876650348119189107672562093075774548344954021996353320740043024254984630442001293206458728448 : Int) = (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833 : Int) * 2940795995205300572576865256988520935156107906277311216722465289218317347098018287681650295781253916666545513681687502440905507024714175929371471217159224186239 * (3293814966235979644403712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))) = N3.frac (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833) (2835006849260936076517449690576065099003404646824859304566141474063876650348119189107672562093075774548344954021996353320740043024254984630442001293206458728448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2835006849260936076517449690576065099003404646824859304566141474063876650348119189107672562093075774548344954021996353320740043024254984630442001293206458728448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833 : Int) * (1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 : Int) = (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833 : Int) * 1 * 2835006849260936076517449690576065099003404646824859304566141474063876650348119189107672562093075774548344954021996353320740043024254984630442001293206458728448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2)))) = N3.frac (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833) (1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G020082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G020082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G020082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((5850990743 : Int) * 1099511627776 - (748926815103 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G020082P04LogUp - q11EdgeS002G020082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748926815103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (748926815103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (748926815103 : Int) = (1 : Int) * 1099511627776 * (748926815103 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082P04LogUp - q11EdgeS002G020082P04LogDown) / q11EdgeS002G020082P04LogDown) = N3.frac (1) (748926815103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-163594556692478322282427405056377236926828118386985838356729852754345422419395083391331270961574115844528782718068223885650222646821842024 : Int) * 1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 - (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833 : Int) * 426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105) * (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 : Int) = (-29936122245834213127418332696542143711922548313686705034160303949672166416216046323183335188730957510497137240295230075720464549781032610992152149208035474645431 : Int) * 426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 * 1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) = N3.frac (-29936122245834213127418332696542143711922548313686705034160303949672166416216046323183335188730957510497137240295230075720464549781032610992152149208035474645431) (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7435101352183889589713083886226824781665194300430644118840111783672009266335799951597308679347952251441906570015420886642489546124173362477984908634488832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29936122245834213127418332696542143711922548313686705034160303949672166416216046323183335188730957510497137240295230075720464549781032610992152149208035474645431 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320) * (7435101352183889589713083886226824781665194300430644118840111783672009266335799951597308679347952251441906570015420886642489546124173362477984908634488832000000000000000000000 : Int) = (7452307987022412403866783663347148536622634401921003183805159620050789438429506643941208250051356274180077301513669087234534694318316679551824468069329785956380051681251627513 : Int) * 77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) + ((q11EdgeS002G020082P04LogK : Rat) * L2.lo)) = N3.frac (7452307987022412403866783663347148536622634401921003183805159620050789438429506643941208250051356274180077301513669087234534694318316679551824468069329785956380051681251627513) (7435101352183889589713083886226824781665194300430644118840111783672009266335799951597308679347952251441906570015420886642489546124173362477984908634488832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-163594556692478322282427405056377236926828118386985838356729852754345422419395083391331270961574115844528782718068223885650222646821842024 : Int) * 1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 + (1208677064054975136679960479936323771256434581924320635933485090062099398914539685646775462210465564638114339363621707203838258942907503842730444040833 : Int) * 426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105) * (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 : Int) = (-29936122112879736081371067661746490918926933475478901022485033996988806509385112442583969767585656667345925130102652745722076757358824127272326726507686630153801 : Int) * 426049551893263313359419740233338532622628059960504057696422285526492667217230948939496038640546183857907273549284282691838415368188041105 * 1417503424630468038258724845288032549501702323412429652283070737031938325174059594553836281046537887274172477010998176660370021512127492315221000646603229364224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) = N3.frac (-29936122112879736081371067661746490918926933475478901022485033996988806509385112442583969767585656667345925130102652745722076757358824127272326726507686630153801) (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748926815103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8662520928297304678247762943426865580288180865298181208396543392972956431619253077828999495284398200008831803956099968480039020351890230815239448395908623892480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29936122112879736081371067661746490918926933475478901022485033996988806509385112442583969767585656667345925130102652745722076757358824127272326726507686630153801 : Int) * 748926815103 + (1 : Int) * 77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320) * (8662520928297304678247762943426865580288180865298181208396543392972956431619253077828999495284398200008831803956099968480039020351890230815239448395908623892480 : Int) = (-3326235790308404097033442151841452107892454703989834210978875709622281061832649130714165888426460853646268947078879623553587697222035377127259886959051221924929 : Int) * 77962688354675742104229866490841790222593627787683630875568890536756607884573277700460995457559583800079486235604899716320351183167012077337155035563177615032320 * 748926815103 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) + ((q11EdgeS002G020082P04LogUp - q11EdgeS002G020082P04LogDown) / q11EdgeS002G020082P04LogDown)) = N3.frac (-3326235790308404097033442151841452107892454703989834210978875709622281061832649130714165888426460853646268947078879623553587697222035377127259886959051221924929) (8662520928297304678247762943426865580288180865298181208396543392972956431619253077828999495284398200008831803956099968480039020351890230815239448395908623892480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8662520928297304678247762943426865580288180865298181208396543392972956431619253077828999495284398200008831803956099968480039020351890230815239448395908623892480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (826122372464876621079231542914091642407243811158960457648901309296889918481755550177478742149772472382434063335046765182498838458241484719776100959387648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3326235790308404097033442151841452107892454703989834210978875709622281061832649130714165888426460853646268947078879623553587697222035377127259886959051221924929 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8662520928297304678247762943426865580288180865298181208396543392972956431619253077828999495284398200008831803956099968480039020351890230815239448395908623892480) * (826122372464876621079231542914091642407243811158960457648901309296889918481755550177478742149772472382434063335046765182498838458241484719776100959387648000000000000000000000 : Int) = (828034222190207453221675493160432417811023612732856104749175181454454739712396468211304550475231445615854539581091175074034041972151399422293692729161198911303583789277897103 : Int) * 8662520928297304678247762943426865580288180865298181208396543392972956431619253077828999495284398200008831803956099968480039020351890230815239448395908623892480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) + ((q11EdgeS002G020082P04LogUp - q11EdgeS002G020082P04LogDown) / q11EdgeS002G020082P04LogDown)) + ((q11EdgeS002G020082P04LogK : Rat) * L2.hi)) = N3.frac (828034222190207453221675493160432417811023612732856104749175181454454739712396468211304550475231445615854539581091175074034041972151399422293692729161198911303583789277897103) (826122372464876621079231542914091642407243811158960457648901309296889918481755550177478742149772472382434063335046765182498838458241484719776100959387648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7435101352183889589713083886226824781665194300430644118840111783672009266335799951597308679347952251441906570015420886642489546124173362477984908634488832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1102056165393 : Int) * 7435101352183889589713083886226824781665194300430644118840111783672009266335799951597308679347952251441906570015420886642489546124173362477984908634488832000000000000000000000 ≤ (7452307987022412403866783663347148536622634401921003183805159620050789438429506643941208250051356274180077301513669087234534694318316679551824468069329785956380051681251627513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3011978139047135608794869773960616794623565830508596280501102355860840573919722597005902809318843880635831609273220327183449751834818246085910955657704580547982467867856601088 rfl
  have hInt115 : (7452307987022412403866783663347148536622634401921003183805159620050789438429506643941208250051356274180077301513669087234534694318316679551824468069329785956380051681251627513 : Int) * 1099511627776 < ((1102056165393 : Int)+1) * 7435101352183889589713083886226824781665194300430644118840111783672009266335799951597308679347952251441906570015420886642489546124173362477984908634488832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4423123213136753980918214112266207987041628469922047838339009427811168692416077354591405870029108370806074960742200559459039794289355116392073952976784251452017532132143398911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) + ((q11EdgeS002G020082P04LogK : Rat) * L2.lo))) = N3.frac (1102056165393) 1099511627776 := root129_rdn_cert (1102056165393 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (826122372464876621079231542914091642407243811158960457648901309296889918481755550177478742149772472382434063335046765182498838458241484719776100959387648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1102056167270 : Int)-1) * 826122372464876621079231542914091642407243811158960457648901309296889918481755550177478742149772472382434063335046765182498838458241484719776100959387648000000000000000000000 < (828034222190207453221675493160432417811023612732856104749175181454454739712396468211304550475231445615854539581091175074034041972151399422293692729161198911303583789277897103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773867431350668291161471661485487824810480707469996161801277283886061717724270122196308665242406567912941216018461572302902683590005805050460537966629146251346819337764732927 rfl
  have hInt119 : (828034222190207453221675493160432417811023612732856104749175181454454739712396468211304550475231445615854539581091175074034041972151399422293692729161198911303583789277897103 : Int) * 1099511627776 ≤ (1102056167270 : Int) * 826122372464876621079231542914091642407243811158960457648901309296889918481755550177478742149772472382434063335046765182498838458241484719776100959387648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52254941114208329917759881428603817596763103688964295847624025410828200757485427981170076907365904469492847316585192879596154868235679669315562992758501748653180662235267072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) + ((q11EdgeS002G020082P04LogUp - q11EdgeS002G020082P04LogDown) / q11EdgeS002G020082P04LogDown)) + ((q11EdgeS002G020082P04LogK : Rat) * L2.hi))) = N3.frac (1102056167270) 1099511627776 := root129_rup_cert (1102056167270 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082P04LogPositive.lo = N3.frac (1102056165393) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G020082P04LogPositive.hi = N3.frac (551028083635) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1102056165393 : Int) * 1099511627776 = (1102056165393 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) + ((q11EdgeS002G020082P04LogK : Rat) * L2.lo))) = q11EdgeS002G020082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1102056167270 : Int) * 549755813888 = (551028083635 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082P04LogY * q11EdgeS002G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P04LogY) * q11EdgeS002G020082P04LogP6) / ((1 : Rat) - (q11EdgeS002G020082P04LogY ^ 2))))) + ((q11EdgeS002G020082P04LogUp - q11EdgeS002G020082P04LogDown) / q11EdgeS002G020082P04LogDown)) + ((q11EdgeS002G020082P04LogK : Rat) * L2.hi))) = q11EdgeS002G020082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082P04LogValue : QI := ⟨((1102056165393 : Rat) / 1099511627776), ((551028083635 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P04LogValue_exact : logI q11EdgeS002G020082P04LogArgument = q11EdgeS002G020082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P04LogArgument q11EdgeS002G020082P04LogK q11EdgeS002G020082P04LogPositive q11EdgeS002G020082P04LogValue q11EdgeS002G020082P04LogK_exact q11EdgeS002G020082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P04LogArgument = N3.frac (4308098260605464032548804569652367029176921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (4308098260605464032548804569652367029176921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4308098260605464032548804569652367029176920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P04LogPositive.lo = N3.frac (1102056165393) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082P04LogPositive.hi = N3.frac (551028083635) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G020082P04LogValue.lo = N3.frac (1102056165393) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082P04LogValue.hi = N3.frac (551028083635) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1102056165393 : Int) * 1099511627776 = (1102056165393 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082P04LogPositive.lo = q11EdgeS002G020082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (551028083635 : Int) * 549755813888 = (551028083635 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G020082P04LogPositive.hi = q11EdgeS002G020082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P04AtanMagnitude : Rat := ((2063787509429578264411 : Rat) / 221086807675000000000)
def q11EdgeS002G020082P04AtanReduced : Rat := ((221086807675000000000 : Rat) / 2063787509429578264411)
def q11EdgeS002G020082P04AtanRatio : Rat := ((221086807675000000000 : Rat) / 2063787509429578264411)
def q11EdgeS002G020082P04AtanDown : Rat := ((14723385685 : Rat) / 137438953472)
def q11EdgeS002G020082P04AtanUp : Rat := ((117787085481 : Rat) / 1099511627776)
def q11EdgeS002G020082P04AtanIndex : Nat := 0
theorem q11EdgeS002G020082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P04AtanArgument = q11EdgeS002G020082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P04AtanArgument = N3.frac (2063787509429578264411) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (2063787509429578264411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2063787509429578264411 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P04AtanMagnitude = N3.frac (2063787509429578264411) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2063787509429578264411 : Int) * 221086807675000000000 = (2063787509429578264411 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082P04AtanArgument = q11EdgeS002G020082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P04AtanMagnitude = q11EdgeS002G020082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P04AtanMagnitude = N3.frac (2063787509429578264411) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (2063787509429578264411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842700701754578264410 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (2063787509429578264411 : Int) = (221086807675000000000 : Int) * 1 * (2063787509429578264411 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P04AtanMagnitude) = N3.frac (221086807675000000000) (2063787509429578264411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P04AtanReduced = N3.frac (221086807675000000000) (2063787509429578264411) := rfl
  have hInt14 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 2063787509429578264411 = (221086807675000000000 : Int) * 2063787509429578264411 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P04AtanMagnitude) = q11EdgeS002G020082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P04AtanIndex_exact : atIdx q11EdgeS002G020082P04AtanReduced = q11EdgeS002G020082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P04AtanReduced = N3.frac (221086807675000000000) (2063787509429578264411) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2063787509429578264411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2063787509429578264410 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 2063787509429578264411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295093048029578264410 rfl
  have hBridge13 : q11EdgeS002G020082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082P04AtanIndex]
theorem q11EdgeS002G020082P04AtanRatio_exact : (q11EdgeS002G020082P04AtanReduced - (q11EdgeS002G020082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P04AtanReduced * ((q11EdgeS002G020082P04AtanIndex : Rat) / 4)) = q11EdgeS002G020082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P04AtanReduced = N3.frac (221086807675000000000) (2063787509429578264411) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 2063787509429578264411) * (2063787509429578264411 : Int) = (221086807675000000000 : Int) * 2063787509429578264411 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082P04AtanReduced - ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (2063787509429578264411) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2063787509429578264411 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082P04AtanReduced * ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P04AtanReduced * ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (2063787509429578264411 : Int) = (221086807675000000000 : Int) * 2063787509429578264411 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P04AtanReduced - ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P04AtanReduced * ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (2063787509429578264411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P04AtanRatio = N3.frac (221086807675000000000) (2063787509429578264411) := rfl
  have hInt35 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2063787509429578264411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 2063787509429578264411 = (221086807675000000000 : Int) * 2063787509429578264411 := rfl
  have hBridge38 : ((q11EdgeS002G020082P04AtanReduced - ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P04AtanReduced * ((q11EdgeS002G020082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P04AtanDown_exact : rdn q11EdgeS002G020082P04AtanRatio = q11EdgeS002G020082P04AtanDown := by
  have hBridge1 : q11EdgeS002G020082P04AtanRatio = N3.frac (221086807675000000000) (2063787509429578264411) := rfl
  have hInt2 : 0 < (2063787509429578264411 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117787085480 : Int) * 2063787509429578264411 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800658910271501147720 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((117787085480 : Int)+1) * 2063787509429578264411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263128599158077116690 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P04AtanRatio) = N3.frac (117787085480) 1099511627776 := root129_rdn_cert (117787085480 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117787085480 : Int) * 137438953472 = (14723385685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P04AtanRatio) = q11EdgeS002G020082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P04AtanUp_exact : rup q11EdgeS002G020082P04AtanRatio = q11EdgeS002G020082P04AtanUp := by
  have hBridge1 : q11EdgeS002G020082P04AtanRatio = N3.frac (221086807675000000000) (2063787509429578264411) := rfl
  have hInt2 : 0 < (2063787509429578264411 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117787085481 : Int)-1) * 2063787509429578264411 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800658910271501147719 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (117787085481 : Int) * 2063787509429578264411 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263128599158077116691 rfl
  have hBridge5 : (rup q11EdgeS002G020082P04AtanRatio) = N3.frac (117787085481) 1099511627776 := root129_rup_cert (117787085481 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P04AtanUp = N3.frac (117787085481) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117787085481 : Int) * 1099511627776 = (117787085481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P04AtanRatio) = q11EdgeS002G020082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P04AtanH0 : Rat := ((1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS002G020082P04AtanH1 : Rat := ((29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151 : Rat) / (693 * 2 ^ 296))
def q11EdgeS002G020082P04AtanH2 : Rat := ((4632861545397489698191384074675796741405186110992025897165564435662797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G020082P04AtanH3 : Rat := ((35012039622156156317246950447854694939767493519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G020082P04AtanH4 : Rat := ((205833122472001023129599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G020082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P04AtanP1 : Rat := ((216778086029262919225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G020082P04AtanP2 : Rat := ((46992738582510515241592525141568874600625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G020082P04AtanP3 : Rat := ((10186995927190127282247801397324033096679013570962243509515625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G020082P04AtanP4 : Rat := ((2208317479484172389304828840497915605222464829940564916138466911937486253250390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G020082P04AtanP5 : Rat := ((478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G020082P04AtanP6 : Rat := ((103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G020082P04AtanH6_exact : hsum (-q11EdgeS002G020082P04AtanDown ^ 2) 6 0 = q11EdgeS002G020082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge8 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (-216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P04AtanH5_exact : hsum (-q11EdgeS002G020082P04AtanDown ^ 2) 5 1 = q11EdgeS002G020082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge8 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (-216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-216778086029262919225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH6)) = q11EdgeS002G020082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P04AtanDown ^ 2) 5 0 q11EdgeS002G020082P04AtanH6 q11EdgeS002G020082P04AtanH5 q11EdgeS002G020082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ecb709062790b8c3 : q11EdgeS002G020082P04AtanH4 = N3.frac (205833122472001023129599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanH4_exact : hsum (-q11EdgeS002G020082P04AtanDown ^ 2) 4 2 = q11EdgeS002G020082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge8 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (-216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P04AtanH4 = N3.frac (205833122472001023129599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ecb709062790b8c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-216778086029262919225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-216778086029262919225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH5) = N3.frac (-216778086029262919225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-216778086029262919225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205833122472001023129599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH5)) = N3.frac (205833122472001023129599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205833122472001023129599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205833122472001023129599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH5)) = q11EdgeS002G020082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P04AtanDown ^ 2) 4 1 q11EdgeS002G020082P04AtanH5 q11EdgeS002G020082P04AtanH4 q11EdgeS002G020082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b692853493e83af : q11EdgeS002G020082P04AtanH3 = N3.frac (35012039622156156317246950447854694939767493519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanH3_exact : hsum (-q11EdgeS002G020082P04AtanDown ^ 2) 3 3 = q11EdgeS002G020082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge8 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (-216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P04AtanH3 = N3.frac (35012039622156156317246950447854694939767493519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5b692853493e83af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P04AtanH4 = N3.frac (205833122472001023129599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ecb709062790b8c3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-216778086029262919225 : Int) * (205833122472001023129599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-44620110330907248420803899431472812243640775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH4) = N3.frac (-44620110330907248420803899431472812243640775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-44620110330907248420803899431472812243640775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35012039622156156317246950447854694939767493519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH4)) = N3.frac (35012039622156156317246950447854694939767493519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35012039622156156317246950447854694939767493519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35012039622156156317246950447854694939767493519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH4)) = q11EdgeS002G020082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P04AtanDown ^ 2) 3 2 q11EdgeS002G020082P04AtanH4 q11EdgeS002G020082P04AtanH3 q11EdgeS002G020082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bad38365a2652d9d : q11EdgeS002G020082P04AtanH2 = N3.frac (4632861545397489698191384074675796741405186110992025897165564435662797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanH2_exact : hsum (-q11EdgeS002G020082P04AtanDown ^ 2) 2 4 = q11EdgeS002G020082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge8 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (-216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P04AtanH2 = N3.frac (4632861545397489698191384074675796741405186110992025897165564435662797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bad38365a2652d9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P04AtanH3 = N3.frac (35012039622156156317246950447854694939767493519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5b692853493e83af
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216778086029262919225 : Int) * (35012039622156156317246950447854694939767493519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7589842937271729246935257830070854560489832042625657037127208002775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH3) = N3.frac (-7589842937271729246935257830070854560489832042625657037127208002775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7589842937271729246935257830070854560489832042625657037127208002775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4632861545397489698191384074675796741405186110992025897165564435662797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH3)) = N3.frac (4632861545397489698191384074675796741405186110992025897165564435662797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4632861545397489698191384074675796741405186110992025897165564435662797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4632861545397489698191384074675796741405186110992025897165564435662797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH3)) = q11EdgeS002G020082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P04AtanDown ^ 2) 2 3 q11EdgeS002G020082P04AtanH3 q11EdgeS002G020082P04AtanH2 q11EdgeS002G020082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34e2a5fe53ae6188 : q11EdgeS002G020082P04AtanH1 = N3.frac (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanH1_exact : hsum (-q11EdgeS002G020082P04AtanDown ^ 2) 1 5 = q11EdgeS002G020082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge8 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (-216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P04AtanH1 = N3.frac (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_34e2a5fe53ae6188
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P04AtanH2 = N3.frac (4632861545397489698191384074675796741405186110992025897165564435662797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bad38365a2652d9d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216778086029262919225 : Int) * (4632861545397489698191384074675796741405186110992025897165564435662797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-200860571729968195832444262591008877779008480744178621882407084384103068719775027589714465 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH2) = N3.frac (-200860571729968195832444262591008877779008480744178621882407084384103068719775027589714465) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-200860571729968195832444262591008877779008480744178621882407084384103068719775027589714465 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH2)) = N3.frac (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH2)) = q11EdgeS002G020082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P04AtanDown ^ 2) 1 4 q11EdgeS002G020082P04AtanH2 q11EdgeS002G020082P04AtanH1 q11EdgeS002G020082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_569dba9d2e1e6f13 : q11EdgeS002G020082P04AtanH0 = N3.frac (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanH0_exact : hsum (-q11EdgeS002G020082P04AtanDown ^ 2) 0 6 = q11EdgeS002G020082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge8 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (-216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P04AtanH0 = N3.frac (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_569dba9d2e1e6f13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P04AtanH1 = N3.frac (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_34e2a5fe53ae6188
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216778086029262919225 : Int) * (29208846336599174674668240363819388322401566452807775996676870653169776946613398667933085151 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-6331837803970816946157592640763193021660293872008824303598338104106363213883256918189498797631249454478759927975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH1) = N3.frac (-6331837803970816946157592640763193021660293872008824303598338104106363213883256918189498797631249454478759927975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-6331837803970816946157592640763193021660293872008824303598338104106363213883256918189498797631249454478759927975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH1)) = N3.frac (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P04AtanDown ^ 2)) * q11EdgeS002G020082P04AtanH1)) = q11EdgeS002G020082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P04AtanDown ^ 2) 0 5 q11EdgeS002G020082P04AtanH1 q11EdgeS002G020082P04AtanH0 q11EdgeS002G020082P04AtanH1_exact hBridge33
theorem q11EdgeS002G020082P04AtanP0_exact : (q11EdgeS002G020082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_985d9b033d95dd5b : q11EdgeS002G020082P04AtanP1 = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanP1_exact : (q11EdgeS002G020082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P04AtanP1 = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_985d9b033d95dd5b
  have hBridge2 : q11EdgeS002G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge10 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (216778086029262919225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04AtanP0 * (q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216778086029262919225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (216778086029262919225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P04AtanP0 * (q11EdgeS002G020082P04AtanDown ^ 2)) = q11EdgeS002G020082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04AtanDown ^ 2) 0 q11EdgeS002G020082P04AtanP0 q11EdgeS002G020082P04AtanP1 q11EdgeS002G020082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da75233b4695b1a1 : q11EdgeS002G020082P04AtanP2 = N3.frac (46992738582510515241592525141568874600625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanP2_exact : (q11EdgeS002G020082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P04AtanP2 = N3.frac (46992738582510515241592525141568874600625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_da75233b4695b1a1
  have hBridge2 : q11EdgeS002G020082P04AtanP1 = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_985d9b033d95dd5b
  have hBridge3 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge10 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216778086029262919225 : Int) * (216778086029262919225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (46992738582510515241592525141568874600625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04AtanP1 * (q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (46992738582510515241592525141568874600625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46992738582510515241592525141568874600625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (46992738582510515241592525141568874600625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P04AtanP1 * (q11EdgeS002G020082P04AtanDown ^ 2)) = q11EdgeS002G020082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04AtanDown ^ 2) 1 q11EdgeS002G020082P04AtanP1 q11EdgeS002G020082P04AtanP2 q11EdgeS002G020082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6103e421962140d : q11EdgeS002G020082P04AtanP3 = N3.frac (10186995927190127282247801397324033096679013570962243509515625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanP3_exact : (q11EdgeS002G020082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P04AtanP3 = N3.frac (10186995927190127282247801397324033096679013570962243509515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a6103e421962140d
  have hBridge2 : q11EdgeS002G020082P04AtanP2 = N3.frac (46992738582510515241592525141568874600625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_da75233b4695b1a1
  have hBridge3 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge10 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46992738582510515241592525141568874600625 : Int) * (216778086029262919225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (10186995927190127282247801397324033096679013570962243509515625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04AtanP2 * (q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (10186995927190127282247801397324033096679013570962243509515625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10186995927190127282247801397324033096679013570962243509515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (10186995927190127282247801397324033096679013570962243509515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P04AtanP2 * (q11EdgeS002G020082P04AtanDown ^ 2)) = q11EdgeS002G020082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04AtanDown ^ 2) 2 q11EdgeS002G020082P04AtanP2 q11EdgeS002G020082P04AtanP3 q11EdgeS002G020082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af9e34071d2ed9e4 : q11EdgeS002G020082P04AtanP4 = N3.frac (2208317479484172389304828840497915605222464829940564916138466911937486253250390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanP4_exact : (q11EdgeS002G020082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P04AtanP4 = N3.frac (2208317479484172389304828840497915605222464829940564916138466911937486253250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_af9e34071d2ed9e4
  have hBridge2 : q11EdgeS002G020082P04AtanP3 = N3.frac (10186995927190127282247801397324033096679013570962243509515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a6103e421962140d
  have hBridge3 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge10 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10186995927190127282247801397324033096679013570962243509515625 : Int) * (216778086029262919225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2208317479484172389304828840497915605222464829940564916138466911937486253250390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04AtanP3 * (q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (2208317479484172389304828840497915605222464829940564916138466911937486253250390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2208317479484172389304828840497915605222464829940564916138466911937486253250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2208317479484172389304828840497915605222464829940564916138466911937486253250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P04AtanP3 * (q11EdgeS002G020082P04AtanDown ^ 2)) = q11EdgeS002G020082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04AtanDown ^ 2) 3 q11EdgeS002G020082P04AtanP3 q11EdgeS002G020082P04AtanP4 q11EdgeS002G020082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44c9fc8ededaf58f : q11EdgeS002G020082P04AtanP5 = N3.frac (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanP5_exact : (q11EdgeS002G020082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P04AtanP5 = N3.frac (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_44c9fc8ededaf58f
  have hBridge2 : q11EdgeS002G020082P04AtanP4 = N3.frac (2208317479484172389304828840497915605222464829940564916138466911937486253250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_af9e34071d2ed9e4
  have hBridge3 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge10 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2208317479484172389304828840497915605222464829940564916138466911937486253250390625 : Int) * (216778086029262919225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04AtanP4 * (q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P04AtanP4 * (q11EdgeS002G020082P04AtanDown ^ 2)) = q11EdgeS002G020082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04AtanDown ^ 2) 4 q11EdgeS002G020082P04AtanP4 q11EdgeS002G020082P04AtanP5 q11EdgeS002G020082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b9c7326a61a8542 : q11EdgeS002G020082P04AtanP6 = N3.frac (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanP6_exact : (q11EdgeS002G020082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P04AtanP6 = N3.frac (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9b9c7326a61a8542
  have hBridge2 : q11EdgeS002G020082P04AtanP5 = N3.frac (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_44c9fc8ededaf58f
  have hBridge3 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14723385685 : Int) * (14723385685 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216778086029262919225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P04AtanDown ^ 2) = (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanDown) := pow_two q11EdgeS002G020082P04AtanDown
  have hBridge10 : (q11EdgeS002G020082P04AtanDown ^ 2) = N3.frac (216778086029262919225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478714836547544973872848597894939892151598443173323132753201480835967677790292806918257824559072265625 : Int) * (216778086029262919225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P04AtanP5 * (q11EdgeS002G020082P04AtanDown ^ 2)) = N3.frac (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P04AtanP5 * (q11EdgeS002G020082P04AtanDown ^ 2)) = q11EdgeS002G020082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P04AtanDown ^ 2) 5 q11EdgeS002G020082P04AtanP5 q11EdgeS002G020082P04AtanP6 q11EdgeS002G020082P04AtanP5_exact hBridge19
def q11EdgeS002G020082P04AtanSeries : QI := ⟨((6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Rat) / (9009 * 2 ^ 481)), ((6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS002G020082P04AtanShifted : QI := ⟨((6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Rat) / (9009 * 2 ^ 481)), ((6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS002G020082P04AtanPositive : QI := ⟨((7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639 : Rat) / (859165191650390625 * 2 ^ 481)), ((7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G020082P04AtanValue : QI := ⟨((1609769243569 : Rat) / 1099511627776), ((1609769243571 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9a5300d4bfa4165a : q11EdgeS002G020082P04AtanSeries.lo = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d45a0bf41f16c1c : q11EdgeS002G020082P04AtanSeries.hi = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanSeries_exact : atser q11EdgeS002G020082P04AtanRatio = q11EdgeS002G020082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P04AtanRatio q11EdgeS002G020082P04AtanDown q11EdgeS002G020082P04AtanUp q11EdgeS002G020082P04AtanH0 q11EdgeS002G020082P04AtanP6 q11EdgeS002G020082P04AtanSeries
    q11EdgeS002G020082P04AtanDown_exact q11EdgeS002G020082P04AtanUp_exact q11EdgeS002G020082P04AtanH0_exact q11EdgeS002G020082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P04AtanDown = N3.frac (14723385685) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G020082P04AtanUp = N3.frac (117787085481) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P04AtanH0 = N3.frac (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_569dba9d2e1e6f13
  have hBridge7 : q11EdgeS002G020082P04AtanP6 = N3.frac (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9b9c7326a61a8542
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (14723385685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14723385685 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (14723385685 : Int) * (1660269132294990004227510302220047620389000064674900022186157968606238191696246562033842148824148934815479320960857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (24444782775679427025461414666896672854053717683698497165461860640125766793320802499679535979547114009170226350648602399132045 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanH0) = N3.frac (24444782775679427025461414666896672854053717683698497165461860640125766793320802499679535979547114009170226350648602399132045) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14723385685 : Int) * (103774886020588241028776012861944602846524063451955191674979634896567639943097691693195654560386979575667446699922119140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1527917671298035523242410420842931046813522647836548754368826329102650445572438768432140312258606623144769459062133819569942626953125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanP6) = N3.frac (1527917671298035523242410420842931046813522647836548754368826329102650445572438768432140312258606623144769459062133819569942626953125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1527917671298035523242410420842931046813522647836548754368826329102650445572438768432140312258606623144769459062133819569942626953125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1527917671298035523242410420842931046813522647836548754368826329102650445572438768432140312258606623144769459062133819569942626953125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanP6) / (13 : Rat)) = N3.frac (1527917671298035523242410420842931046813522647836548754368826329102650445572438768432140312258606623144769459062133819569942626953125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((24444782775679427025461414666896672854053717683698497165461860640125766793320802499679535979547114009170226350648602399132045 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1527917671298035523242410420842931046813522647836548754368826329102650445572438768432140312258606623144769459062133819569942626953125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanH0) - ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanP6) / (13 : Rat))) = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((24444782775679427025461414666896672854053717683698497165461860640125766793320802499679535979547114009170226350648602399132045 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1527917671298035523242410420842931046813522647836548754368826329102650445572438768432140312258606623144769459062133819569942626953125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (6002735588767741290687232527446629157005159908007219005023272015134387599330897733441114593201525661546248600709814223099265420346017979305695908265 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanH0) + ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanP6) / (13 : Rat))) = N3.frac (6002735588767741290687232527446629157005159908007219005023272015134387599330897733441114593201525661546248600709814223099265420346017979305695908265) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((117787085481 : Int) * 137438953472 - (14723385685 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G020082P04AtanUp - q11EdgeS002G020082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((6002735588767741290687232527446629157005159908007219005023272015134387599330897733441114593201525661546248600709814223099265420346017979305695908265 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanH0) + ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P04AtanUp - q11EdgeS002G020082P04AtanDown)) = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082P04AtanSeries.lo = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a5300d4bfa4165a
  have hBridge52 : q11EdgeS002G020082P04AtanSeries.hi = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d45a0bf41f16c1c
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanH0) - ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanP6) / (13 : Rat))) = q11EdgeS002G020082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanH0) + ((q11EdgeS002G020082P04AtanDown * q11EdgeS002G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P04AtanUp - q11EdgeS002G020082P04AtanDown)) = q11EdgeS002G020082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8b2cb2431805321d : q11EdgeS002G020082P04AtanShifted.lo = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32de8befc1c430ef : q11EdgeS002G020082P04AtanShifted.hi = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanShifted_exact : atanS q11EdgeS002G020082P04AtanReduced = q11EdgeS002G020082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P04AtanReduced q11EdgeS002G020082P04AtanRatio q11EdgeS002G020082P04AtanIndex q11EdgeS002G020082P04AtanSeries q11EdgeS002G020082P04AtanShifted
    q11EdgeS002G020082P04AtanIndex_exact q11EdgeS002G020082P04AtanRatio_exact q11EdgeS002G020082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P04AtanSeries.lo = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a5300d4bfa4165a
  have hBridge5 : q11EdgeS002G020082P04AtanSeries.hi = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d45a0bf41f16c1c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082P04AtanSeries.lo) = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082P04AtanSeries.hi) = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082P04AtanShifted.lo = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b2cb2431805321d
  have hBridge17 : q11EdgeS002G020082P04AtanShifted.hi = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32de8befc1c430ef
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082P04AtanSeries.lo) = q11EdgeS002G020082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082P04AtanSeries.hi) = q11EdgeS002G020082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e702266203177abd : q11EdgeS002G020082P04AtanPositive.lo = N3.frac (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_304f1edf990b0acd : q11EdgeS002G020082P04AtanPositive.hi = N3.frac (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P04AtanPositive_exact : atanP q11EdgeS002G020082P04AtanMagnitude = q11EdgeS002G020082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P04AtanMagnitude q11EdgeS002G020082P04AtanReduced q11EdgeS002G020082P04AtanShifted q11EdgeS002G020082P04AtanPositive
    q11EdgeS002G020082P04AtanReduced_exact q11EdgeS002G020082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P04AtanMagnitude = N3.frac (2063787509429578264411) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (2063787509429578264411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842700701754578264410 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P04AtanShifted.lo = N3.frac (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b2cb2431805321d
  have hBridge24 : q11EdgeS002G020082P04AtanShifted.hi = N3.frac (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32de8befc1c430ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (6002735588818898244337069421797870236577527352147781153604772393299043421240416322086533357976882342607813412914008829014506451572605582634384888233 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P04AtanShifted.hi) = N3.frac (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (6002735588765623596794813450211415176161871605576335462633370558560832406038761459923551193068478715073458171930135572629005302872094038824738877015 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P04AtanShifted.lo) = N3.frac (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P04AtanPositive.lo = N3.frac (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e702266203177abd
  have hBridge46 : q11EdgeS002G020082P04AtanPositive.hi = N3.frac (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_304f1edf990b0acd
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P04AtanShifted.hi) = q11EdgeS002G020082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P04AtanShifted.lo) = q11EdgeS002G020082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P04AtanValue_exact : atanI q11EdgeS002G020082P04AtanArgument = q11EdgeS002G020082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P04AtanArgument q11EdgeS002G020082P04AtanMagnitude q11EdgeS002G020082P04AtanPositive q11EdgeS002G020082P04AtanValue
    q11EdgeS002G020082P04AtanMagnitude_exact q11EdgeS002G020082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P04AtanArgument = N3.frac (2063787509429578264411) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (2063787509429578264411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2063787509429578264411 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P04AtanPositive.lo = N3.frac (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e702266203177abd
  have hBridge10 : q11EdgeS002G020082P04AtanPositive.hi = N3.frac (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_304f1edf990b0acd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1609769243569 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4486887792600620572637385347320575873802660631294473125125070437503128689617688530666288192164527686596429497468762942061953360235506291698137657393967892858404864 rfl
  have hInt13 : (7853592927955162183428718672569672912370898660348938798108870422730845426692050371010392608552645654223340602287107017741455069415199605847372578805393783893481639 : Int) * 1099511627776 < ((1609769243569 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 877307590432516560487311278046900636910748919805060928313143873956407671128174138642152527916610765586126811749215013883078914562831294194419142606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P04AtanPositive.lo) = N3.frac (1609769243569) 1099511627776 := root129_rdn_cert (1609769243569 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1609769243571 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4708944121184319192272900971942589353499115528117532290734262162107609138791013888266984751573177613168532108791448373400869021333544555920019163411404597911093247 rfl
  have hInt17 : (7853592927960242849763204136521205543342885797285461476813732353712567139394091645334393148795668221233361203350726941148751246032367943332332841041697788717475673 : Int) * 1099511627776 ≤ (1609769243571 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 655251261848817940851795653424887157214294022982001762703952149351927221954848781041455968507960839014024200426529582544163253464793029972537636588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G020082P04AtanPositive.hi) = N3.frac (1609769243571) 1099511627776 := root129_rup_cert (1609769243571 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P04AtanValue.lo = N3.frac (1609769243569) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082P04AtanValue.hi = N3.frac (1609769243571) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609769243569 : Int) * 1099511627776 = (1609769243569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P04AtanPositive.lo) = q11EdgeS002G020082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609769243571 : Int) * 1099511627776 = (1609769243571 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P04AtanPositive.hi) = q11EdgeS002G020082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P04 : EV := ⟨⟨((-154290554777 : Rat) / 274877906944), ((-308581108783 : Rat) / 549755813888)⟩, ⟨((1102056165393 : Rat) / 2199023255552), ((551028083635 : Rat) / 1099511627776)⟩, ⟨((1609769243569 : Rat) / 1099511627776), ((1609769243571 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082P04AtU_exact : edge q11EdgeS002G020082P04U q11EdgeS002G020082Y = q11EdgeS002G020082P04 := by
  refine q11Edge082_exact q11EdgeS002G020082P04U q11EdgeS002G020082Y q11EdgeS002G020082P04LogArgument q11EdgeS002G020082P04AtanArgument q11EdgeS002G020082P04LogValue q11EdgeS002G020082P04AtanValue q11EdgeS002G020082P04
    q11EdgeS002G020082P04LogArgument_exact q11EdgeS002G020082P04AtanArgument_exact q11EdgeS002G020082P04LogValue_exact q11EdgeS002G020082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P04U = N3.frac (2063787509429578264411) (1257456665819175445000) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (2063787509429578264411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2063787509429578264411 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P04LogValue.lo = N3.frac (1102056165393) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082P04LogValue.hi = N3.frac (551028083635) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1102056165393 : Int) * (2199023255552 : Int) = (1102056165393 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.lo) = N3.frac (1102056165393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (551028083635 : Int) * (1099511627776 : Int) = (551028083635 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.hi) = N3.frac (551028083635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P04AtanValue.lo = N3.frac (1609769243569) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082P04AtanValue.hi = N3.frac (1609769243571) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1102056165393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1096967090159 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1096967090159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2063787509429578264411 : Int) * (-1096967090159 : Int) * (2765176450985246508012158320640000 : Int) = (-2263906978925454242637488178031349 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2263906978925454242637488178031349) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1609769243569 : Int) * (4320588204664447668768997376 : Int) = (1112183572356467917475234375 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.lo) = N3.frac (1112183572356467917475234375) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2263906978925454242637488178031349 : Int) * 4320588204664447668768997376 + (1112183572356467917475234375 : Int) * 2765176450985246508012158320640000) * (2765176450985246508012158320640000 : Int) = (-1552109492617314775453338178031349 : Int) * 2765176450985246508012158320640000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.lo)) = N3.frac (-1552109492617314775453338178031349) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((551028083635 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548483544141 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.hi) - (1 : Rat)) = N3.frac (-548483544141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (106352940422509481077390704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2063787509429578264411 : Int) * (-548483544141 : Int) * (106352940422509481077390704640000 : Int) = (-87073345194297118747621914451227 : Int) * 1257456665819175445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.hi) - (1 : Rat))) = N3.frac (-87073345194297118747621914451227) (106352940422509481077390704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1609769243571 : Int) * (4320588204664447668768997376 : Int) = (1112183572357849710023203125 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.hi) = N3.frac (1112183572357849710023203125) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (106352940422509481077390704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-87073345194297118747621914451227 : Int) * 4320588204664447668768997376 + (1112183572357849710023203125 : Int) * 106352940422509481077390704640000) * (1382588225492623254006079160320000 : Int) = (-776054744371350636511659887865951 : Int) * 106352940422509481077390704640000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.hi)) = N3.frac (-776054744371350636511659887865951) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2765176450985246508012158320640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-617162219108 : Int) * 2765176450985246508012158320640000 ≤ (-1552109492617314775453338178031349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 993304452315742550554376641970176 rfl
  have hInt80 : (-1552109492617314775453338178031349 : Int) * 1099511627776 < ((-617162219108 : Int)+1) * 2765176450985246508012158320640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1771871998669503957457781678669823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.lo))) = N3.frac (-617162219108) 1099511627776 := root129_rdn_cert (-617162219108 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382588225492623254006079160320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-617162217566 : Int)-1) * 1382588225492623254006079160320000 < (-776054744371350636511659887865951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19496271874469370859098445185023 rfl
  have hInt84 : (-776054744371350636511659887865951 : Int) * 1099511627776 ≤ (-617162217566 : Int) * 1382588225492623254006079160320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1363091953618153883146980715134976 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.hi))) = N3.frac (-617162217566) 1099511627776 := root129_rup_cert (-617162217566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P04.g.lo = N3.frac (-154290554777) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-617162219108 : Int) * 274877906944 = (-154290554777 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.lo))) = q11EdgeS002G020082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P04.g.hi = N3.frac (-308581108783) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-617162217566 : Int) * 549755813888 = (-308581108783 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P04AtanValue.hi))) = q11EdgeS002G020082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P04.l.lo = N3.frac (1102056165393) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1102056165393 : Int) * 2199023255552 = (1102056165393 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.lo) = q11EdgeS002G020082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P04.l.hi = N3.frac (551028083635) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (551028083635 : Int) * 1099511627776 = (551028083635 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P04LogValue.hi) = q11EdgeS002G020082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P04.a.lo = N3.frac (1609769243569) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1609769243569 : Int) * 1099511627776 = (1609769243569 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082P04AtanValue.lo = q11EdgeS002G020082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P04.a.hi = N3.frac (1609769243571) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1609769243571 : Int) * 1099511627776 = (1609769243571 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082P04AtanValue.hi = q11EdgeS002G020082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P04_exact : edge (q11EdgeS002G020082X - pinnedEdge 4) q11EdgeS002G020082Y = q11EdgeS002G020082P04 := by
  rw [q11EdgeS002G020082P04U_exact]
  exact q11EdgeS002G020082P04AtU_exact

end Li2Lean.P0.Q11Data
end
