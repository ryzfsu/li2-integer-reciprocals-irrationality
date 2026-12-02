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
def q11EdgeS002G020082P02U : Rat := ((2378151675884372125661 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082P02LogArgument : Rat := ((5704484770039570168615774320996155574686921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082P02AtanArgument : Rat := ((2378151675884372125661 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082P02U_exact : q11EdgeS002G020082X - pinnedEdge 2 = q11EdgeS002G020082P02U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (16 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (2378151675884372125661 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 2) = N3.frac (2378151675884372125661) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P02U = N3.frac (2378151675884372125661) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2378151675884372125661 : Int) * 1257456665819175445000 = (2378151675884372125661 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 2) = q11EdgeS002G020082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P02LogArgument_exact : q11EdgeS002G020082P02U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P02LogArgument := by
  have hBridge1 : q11EdgeS002G020082P02U = N3.frac (2378151675884372125661) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378151675884372125661 : Int) * (2378151675884372125661 : Int) * (1581197266413077471910230259690948025000000 : Int) = (5655605393511647729710149320996155574686921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082P02U * q11EdgeS002G020082P02U) = N3.frac (5655605393511647729710149320996155574686921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02U ^ 2) = (q11EdgeS002G020082P02U * q11EdgeS002G020082P02U) := pow_two q11EdgeS002G020082P02U
  have hBridge8 : (q11EdgeS002G020082P02U ^ 2) = N3.frac (5655605393511647729710149320996155574686921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5655605393511647729710149320996155574686921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (5704484770039570168615774320996155574686921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P02U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (5704484770039570168615774320996155574686921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P02LogArgument = N3.frac (5704484770039570168615774320996155574686921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5704484770039570168615774320996155574686921 : Int) * 1581197266413077471910230259690948025000000 = (5704484770039570168615774320996155574686921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082P02U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P02AtanArgument_exact : q11EdgeS002G020082P02U / q11EdgeS002G020082Y = q11EdgeS002G020082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P02U = N3.frac (2378151675884372125661) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2378151675884372125661 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (2378151675884372125661 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P02U / q11EdgeS002G020082Y) = N3.frac (2378151675884372125661) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P02AtanArgument = N3.frac (2378151675884372125661) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2378151675884372125661 : Int) * 221086807675000000000 = (2378151675884372125661 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P02U / q11EdgeS002G020082Y) = q11EdgeS002G020082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P02LogK : Int := 2
def q11EdgeS002G020082P02LogDown : Rat := ((495838459593 : Rat) / 549755813888)
def q11EdgeS002G020082P02LogUp : Rat := ((991676919187 : Rat) / 1099511627776)
def q11EdgeS002G020082P02LogY : Rat := ((-53917354295 : Rat) / 1045594273481)
theorem q11EdgeS002G020082P02LogK_exact : logRed q11EdgeS002G020082P02LogArgument = q11EdgeS002G020082P02LogK := by
  have hBridge1 : q11EdgeS002G020082P02LogArgument = N3.frac (5704484770039570168615774320996155574686921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (57130290941990103644771670608211495271481 : Int) * 5704484770039570168615774320996155574686921 + (-206108928663789632297150748825722825663859 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P02LogArgument.num = (5704484770039570168615774320996155574686921 : Int) ∧ q11EdgeS002G020082P02LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (57130290941990103644771670608211495271481) (-206108928663789632297150748825722825663859) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5704484770039570168615774320996155574686921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5704484770039570168615774320996155574686921 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5704484770039570168615774320996155574686921 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5704484770039570168615774320996155574686921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (5704484770039570168615774320996155574686921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P02LogArgument / pow2z (2 : Int)) = N3.frac (5704484770039570168615774320996155574686921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6324789065652309887640921038763792100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6324789065652309887640921038763792099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5704484770039570168615774320996155574686921 : Int) * 3 ≤ (4 : Int) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8185701952490529044716361192066701675939237 rfl
  have hBridge42 : (q11EdgeS002G020082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6324789065652309887640921038763792100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6324789065652309887640921038763792099999999 rfl
  have hInt45 : (2 : Int) * 6324789065652309887640921038763792100000000 ≤ (5704484770039570168615774320996155574686921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4463876178814090730565480885460882524060763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5704484770039570168615774320996155574686921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G020082P02LogDown_exact : rdn (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK) = q11EdgeS002G020082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogArgument = N3.frac (5704484770039570168615774320996155574686921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5704484770039570168615774320996155574686921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (5704484770039570168615774320996155574686921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK) = N3.frac (5704484770039570168615774320996155574686921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6324789065652309887640921038763792100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991676919186 : Int) * 6324789065652309887640921038763792100000000 ≤ (5704484770039570168615774320996155574686921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226671205786419244375918067548019687517696 rfl
  have hInt18 : (5704484770039570168615774320996155574686921 : Int) * 1099511627776 < ((991676919186 : Int)+1) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4098117859865890643265002971215772412482303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK)) = N3.frac (991676919186) 1099511627776 := root129_rdn_cert (991676919186 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P02LogDown = N3.frac (495838459593) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991676919186 : Int) * 549755813888 = (495838459593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK)) = q11EdgeS002G020082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P02LogUp_exact : rup (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK) = q11EdgeS002G020082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogArgument = N3.frac (5704484770039570168615774320996155574686921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5704484770039570168615774320996155574686921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (5704484770039570168615774320996155574686921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK) = N3.frac (5704484770039570168615774320996155574686921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6324789065652309887640921038763792100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991676919187 : Int)-1) * 6324789065652309887640921038763792100000000 < (5704484770039570168615774320996155574686921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226671205786419244375918067548019687517695 rfl
  have hInt18 : (5704484770039570168615774320996155574686921 : Int) * 1099511627776 ≤ (991676919187 : Int) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4098117859865890643265002971215772412482304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK)) = N3.frac (991676919187) 1099511627776 := root129_rup_cert (991676919187 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P02LogUp = N3.frac (991676919187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991676919187 : Int) * 1099511627776 = (991676919187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P02LogArgument / pow2z q11EdgeS002G020082P02LogK)) = q11EdgeS002G020082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P02LogY_exact : logCoordinate q11EdgeS002G020082P02LogDown = q11EdgeS002G020082P02LogY := by
  have hBridge1 : q11EdgeS002G020082P02LogDown = N3.frac (495838459593) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((495838459593 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-53917354295 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P02LogDown - (1 : Rat)) = N3.frac (-53917354295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((495838459593 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1045594273481 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P02LogDown + (1 : Rat)) = N3.frac (1045594273481) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53917354295 : Int) * 549755813888 * (1045594273481 : Int) = (-53917354295 : Int) * 549755813888 * (1045594273481 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P02LogDown - (1 : Rat)) / (q11EdgeS002G020082P02LogDown + (1 : Rat))) = N3.frac (-53917354295) (1045594273481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P02LogDown = ((q11EdgeS002G020082P02LogDown - (1 : Rat)) / (q11EdgeS002G020082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P02LogDown = N3.frac (-53917354295) (1045594273481) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt23 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53917354295 : Int) * 1045594273481 = (-53917354295 : Int) * 1045594273481 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P02LogDown = q11EdgeS002G020082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P02LogH0 : Rat := ((154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124 : Rat) / 154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299)
def q11EdgeS002G020082P02LogH1 : Rat := ((47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673 : Rat) / 141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059)
def q11EdgeS002G020082P02LogH2 : Rat := ((129610494553420246567979046580270405735927241389974245872354772793983933344 : Rat) / 646821392665766838117720274882756350505697836534127871509534358056836756095)
def q11EdgeS002G020082P02LogH3 : Rat := ((118573379003637144178145995163218387792466122816079 : Rat) / 828296867147946983709977396430158686986575817834453)
def q11EdgeS002G020082P02LogH4 : Rat := ((12052104961946415412954196 : Rat) / 108233471088889761765878739)
def q11EdgeS002G020082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P02LogP1 : Rat := ((2907081094172554947025 : Rat) / 1093267384736260219857361)
def q11EdgeS002G020082P02LogP2 : Rat := ((8451120488095499284374873300442800556350625 : Rat) / 1195233574528062025555522938571657556979185884321)
def q11EdgeS002G020082P02LogP3 : Rat := ((24568092595516760684221934802518878998378577931627472624200640625 : Rat) / 1306709884173266339631758131076275455567066336432581558605119915266336881)
def q11EdgeS002G020082P02LogP4 : Rat := ((71421437504307510061548780156868775427451669561767450892703061834329423026017937890625 : Rat) / 1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041)
def q11EdgeS002G020082P02LogP5 : Rat := ((207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625 : Rat) / 1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801)
def q11EdgeS002G020082P02LogP6 : Rat := ((603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625 : Rat) / 1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161)
theorem q11EdgeS002G020082P02LogH6_exact : hsum (q11EdgeS002G020082P02LogY ^ 2) 6 0 = q11EdgeS002G020082P02LogH6 := by
  have hBridge1 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt2 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge6 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge8 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P02LogH5_exact : hsum (q11EdgeS002G020082P02LogY ^ 2) 5 1 = q11EdgeS002G020082P02LogH5 := by
  have hBridge1 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt2 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge6 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge8 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2907081094172554947025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1093267384736260219857361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH6)) = q11EdgeS002G020082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 5 0 q11EdgeS002G020082P02LogH6 q11EdgeS002G020082P02LogH5 q11EdgeS002G020082P02LogH6_exact hBridge32
theorem q11EdgeS002G020082P02LogH4_exact : hsum (q11EdgeS002G020082P02LogY ^ 2) 4 2 = q11EdgeS002G020082P02LogH4 := by
  have hBridge1 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt2 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge6 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge8 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogH4 = N3.frac (12052104961946415412954196) (108233471088889761765878739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12025941232098862418430971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2907081094172554947025 : Int) * (1 : Int) * (12025941232098862418430971 : Int) = (2907081094172554947025 : Int) * 1093267384736260219857361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH5) = N3.frac (2907081094172554947025) (12025941232098862418430971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12025941232098862418430971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108233471088889761765878739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12025941232098862418430971 + (2907081094172554947025 : Int) * 9) * (108233471088889761765878739 : Int) = (12052104961946415412954196 : Int) * 9 * 12025941232098862418430971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH5)) = N3.frac (12052104961946415412954196) (108233471088889761765878739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108233471088889761765878739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108233471088889761765878739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12052104961946415412954196 : Int) * 108233471088889761765878739 = (12052104961946415412954196 : Int) * 108233471088889761765878739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH5)) = q11EdgeS002G020082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 4 1 q11EdgeS002G020082P02LogH5 q11EdgeS002G020082P02LogH4 q11EdgeS002G020082P02LogH5_exact hBridge32
theorem q11EdgeS002G020082P02LogH3_exact : hsum (q11EdgeS002G020082P02LogY ^ 2) 3 3 = q11EdgeS002G020082P02LogH3 := by
  have hBridge1 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt2 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge6 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge8 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogH3 = N3.frac (118573379003637144178145995163218387792466122816079) (828296867147946983709977396430158686986575817834453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P02LogH4 = N3.frac (12052104961946415412954196) (108233471088889761765878739) := rfl
  have hInt19 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108233471088889761765878739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118328123878278140529996770918594098140939402547779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2907081094172554947025 : Int) * (12052104961946415412954196 : Int) * (118328123878278140529996770918594098140939402547779 : Int) = (35036446479857664021317749232041378789531466900 : Int) * 1093267384736260219857361 * 108233471088889761765878739 := rfl
  have hBridge23 : ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH4) = N3.frac (35036446479857664021317749232041378789531466900) (118328123878278140529996770918594098140939402547779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118328123878278140529996770918594098140939402547779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (828296867147946983709977396430158686986575817834453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118328123878278140529996770918594098140939402547779 + (35036446479857664021317749232041378789531466900 : Int) * 7) * (828296867147946983709977396430158686986575817834453 : Int) = (118573379003637144178145995163218387792466122816079 : Int) * 7 * 118328123878278140529996770918594098140939402547779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH4)) = N3.frac (118573379003637144178145995163218387792466122816079) (828296867147946983709977396430158686986575817834453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (828296867147946983709977396430158686986575817834453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (828296867147946983709977396430158686986575817834453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118573379003637144178145995163218387792466122816079 : Int) * 828296867147946983709977396430158686986575817834453 = (118573379003637144178145995163218387792466122816079 : Int) * 828296867147946983709977396430158686986575817834453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH4)) = q11EdgeS002G020082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 3 2 q11EdgeS002G020082P02LogH4 q11EdgeS002G020082P02LogH3 q11EdgeS002G020082P02LogH4_exact hBridge32
theorem q11EdgeS002G020082P02LogH2_exact : hsum (q11EdgeS002G020082P02LogY ^ 2) 2 4 = q11EdgeS002G020082P02LogH2 := by
  have hBridge1 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt2 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge6 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge8 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogH2 = N3.frac (129610494553420246567979046580270405735927241389974245872354772793983933344) (646821392665766838117720274882756350505697836534127871509534358056836756095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P02LogH3 = N3.frac (118573379003637144178145995163218387792466122816079) (828296867147946983709977396430158686986575817834453) := rfl
  have hInt19 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (828296867147946983709977396430158686986575817834453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129364278533153367623544054976551270101139567306825574301906871611367351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2907081094172554947025 : Int) * (118573379003637144178145995163218387792466122816079 : Int) * (129364278533153367623544054976551270101139567306825574301906871611367351219 : Int) = (49243204053375788886998320743827126957534816629734314089580236523316425 : Int) * 1093267384736260219857361 * 828296867147946983709977396430158686986575817834453 := rfl
  have hBridge23 : ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH3) = N3.frac (49243204053375788886998320743827126957534816629734314089580236523316425) (129364278533153367623544054976551270101139567306825574301906871611367351219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129364278533153367623544054976551270101139567306825574301906871611367351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646821392665766838117720274882756350505697836534127871509534358056836756095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129364278533153367623544054976551270101139567306825574301906871611367351219 + (49243204053375788886998320743827126957534816629734314089580236523316425 : Int) * 5) * (646821392665766838117720274882756350505697836534127871509534358056836756095 : Int) = (129610494553420246567979046580270405735927241389974245872354772793983933344 : Int) * 5 * 129364278533153367623544054976551270101139567306825574301906871611367351219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH3)) = N3.frac (129610494553420246567979046580270405735927241389974245872354772793983933344) (646821392665766838117720274882756350505697836534127871509534358056836756095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646821392665766838117720274882756350505697836534127871509534358056836756095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646821392665766838117720274882756350505697836534127871509534358056836756095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129610494553420246567979046580270405735927241389974245872354772793983933344 : Int) * 646821392665766838117720274882756350505697836534127871509534358056836756095 = (129610494553420246567979046580270405735927241389974245872354772793983933344 : Int) * 646821392665766838117720274882756350505697836534127871509534358056836756095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH3)) = q11EdgeS002G020082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 2 3 q11EdgeS002G020082P02LogH3 q11EdgeS002G020082P02LogH2 q11EdgeS002G020082P02LogH3_exact hBridge32
theorem q11EdgeS002G020082P02LogH1_exact : hsum (q11EdgeS002G020082P02LogY ^ 2) 1 5 = q11EdgeS002G020082P02LogH1 := by
  have hBridge1 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt2 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge6 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge8 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogH1 = N3.frac (47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673) (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P02LogH2 = N3.frac (129610494553420246567979046580270405735927241389974245872354772793983933344) (646821392665766838117720274882756350505697836534127871509534358056836756095) := rfl
  have hInt19 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646821392665766838117720274882756350505697836534127871509534358056836756095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2907081094172554947025 : Int) * (129610494553420246567979046580270405735927241389974245872354772793983933344 : Int) * (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) = (75357643664520580771227950756149902473318361455261318519946298122534950459114081438575010220320 : Int) * 1093267384736260219857361 * 646821392665766838117720274882756350505697836534127871509534358056836756095 := rfl
  have hBridge23 : ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH2) = N3.frac (75357643664520580771227950756149902473318361455261318519946298122534950459114081438575010220320) (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 + (75357643664520580771227950756149902473318361455261318519946298122534950459114081438575010220320 : Int) * 3) * (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) = (47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673 : Int) * 3 * 141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH2)) = N3.frac (47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673) (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673 : Int) * 141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 = (47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673 : Int) * 141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH2)) = q11EdgeS002G020082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 1 4 q11EdgeS002G020082P02LogH2 q11EdgeS002G020082P02LogH1 q11EdgeS002G020082P02LogH2_exact hBridge32
theorem q11EdgeS002G020082P02LogH0_exact : hsum (q11EdgeS002G020082P02LogY ^ 2) 0 6 = q11EdgeS002G020082P02LogH0 := by
  have hBridge1 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt2 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge6 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge8 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P02LogH0 = N3.frac (154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124) (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P02LogH1 = N3.frac (47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673) (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059) := rfl
  have hInt19 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2907081094172554947025 : Int) * (47218606467075757796468124686598599335014419253645016125658316242873686733610023196620035200044673 : Int) * (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) = (137268318153609873093356165043276751281098506465353630308150275249249448435896078851880071871366168166709605827148447825 : Int) * 1093267384736260219857361 * 141429746470233711647090690207527348297623302676569264421415109834253455349452727345544380569473059 := rfl
  have hBridge23 : ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH1) = N3.frac (137268318153609873093356165043276751281098506465353630308150275249249448435896078851880071871366168166709605827148447825) (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 + (137268318153609873093356165043276751281098506465353630308150275249249448435896078851880071871366168166709605827148447825 : Int) * 1) * (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) = (154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124 : Int) * 1 * 154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH1)) = N3.frac (154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124) (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124 : Int) * 154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 = (154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124 : Int) * 154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P02LogY ^ 2) * q11EdgeS002G020082P02LogH1)) = q11EdgeS002G020082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 0 5 q11EdgeS002G020082P02LogH1 q11EdgeS002G020082P02LogH0 q11EdgeS002G020082P02LogH1_exact hBridge32
theorem q11EdgeS002G020082P02LogP0_exact : (q11EdgeS002G020082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P02LogP0 := by
  have hBridge1 : q11EdgeS002G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P02LogP1_exact : (q11EdgeS002G020082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P02LogP1 := by
  have hBridge1 : q11EdgeS002G020082P02LogP1 = N3.frac (2907081094172554947025) (1093267384736260219857361) := rfl
  have hBridge2 : q11EdgeS002G020082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt4 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge8 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge10 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2907081094172554947025 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1 * 1093267384736260219857361 := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogP0 * (q11EdgeS002G020082P02LogY ^ 2)) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2907081094172554947025 : Int) * 1093267384736260219857361 = (2907081094172554947025 : Int) * 1093267384736260219857361 := rfl
  have hBridge19 : (q11EdgeS002G020082P02LogP0 * (q11EdgeS002G020082P02LogY ^ 2)) = q11EdgeS002G020082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 0 q11EdgeS002G020082P02LogP0 q11EdgeS002G020082P02LogP1 q11EdgeS002G020082P02LogP0_exact hBridge19
theorem q11EdgeS002G020082P02LogP2_exact : (q11EdgeS002G020082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P02LogP2 := by
  have hBridge1 : q11EdgeS002G020082P02LogP2 = N3.frac (8451120488095499284374873300442800556350625) (1195233574528062025555522938571657556979185884321) := rfl
  have hBridge2 : q11EdgeS002G020082P02LogP1 = N3.frac (2907081094172554947025) (1093267384736260219857361) := rfl
  have hBridge3 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt4 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge8 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge10 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge9.trans hBridge8
  have hInt11 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1195233574528062025555522938571657556979185884321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2907081094172554947025 : Int) * (2907081094172554947025 : Int) * (1195233574528062025555522938571657556979185884321 : Int) = (8451120488095499284374873300442800556350625 : Int) * 1093267384736260219857361 * 1093267384736260219857361 := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogP1 * (q11EdgeS002G020082P02LogY ^ 2)) = N3.frac (8451120488095499284374873300442800556350625) (1195233574528062025555522938571657556979185884321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1195233574528062025555522938571657556979185884321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1195233574528062025555522938571657556979185884321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8451120488095499284374873300442800556350625 : Int) * 1195233574528062025555522938571657556979185884321 = (8451120488095499284374873300442800556350625 : Int) * 1195233574528062025555522938571657556979185884321 := rfl
  have hBridge19 : (q11EdgeS002G020082P02LogP1 * (q11EdgeS002G020082P02LogY ^ 2)) = q11EdgeS002G020082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 1 q11EdgeS002G020082P02LogP1 q11EdgeS002G020082P02LogP2 q11EdgeS002G020082P02LogP1_exact hBridge19
theorem q11EdgeS002G020082P02LogP3_exact : (q11EdgeS002G020082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P02LogP3 := by
  have hBridge1 : q11EdgeS002G020082P02LogP3 = N3.frac (24568092595516760684221934802518878998378577931627472624200640625) (1306709884173266339631758131076275455567066336432581558605119915266336881) := rfl
  have hBridge2 : q11EdgeS002G020082P02LogP2 = N3.frac (8451120488095499284374873300442800556350625) (1195233574528062025555522938571657556979185884321) := rfl
  have hBridge3 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt4 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge8 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge10 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge9.trans hBridge8
  have hInt11 : (1195233574528062025555522938571657556979185884321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1306709884173266339631758131076275455567066336432581558605119915266336881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8451120488095499284374873300442800556350625 : Int) * (2907081094172554947025 : Int) * (1306709884173266339631758131076275455567066336432581558605119915266336881 : Int) = (24568092595516760684221934802518878998378577931627472624200640625 : Int) * 1195233574528062025555522938571657556979185884321 * 1093267384736260219857361 := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogP2 * (q11EdgeS002G020082P02LogY ^ 2)) = N3.frac (24568092595516760684221934802518878998378577931627472624200640625) (1306709884173266339631758131076275455567066336432581558605119915266336881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1306709884173266339631758131076275455567066336432581558605119915266336881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1306709884173266339631758131076275455567066336432581558605119915266336881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24568092595516760684221934802518878998378577931627472624200640625 : Int) * 1306709884173266339631758131076275455567066336432581558605119915266336881 = (24568092595516760684221934802518878998378577931627472624200640625 : Int) * 1306709884173266339631758131076275455567066336432581558605119915266336881 := rfl
  have hBridge19 : (q11EdgeS002G020082P02LogP2 * (q11EdgeS002G020082P02LogY ^ 2)) = q11EdgeS002G020082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 2 q11EdgeS002G020082P02LogP2 q11EdgeS002G020082P02LogP3 q11EdgeS002G020082P02LogP2_exact hBridge19
theorem q11EdgeS002G020082P02LogP4_exact : (q11EdgeS002G020082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P02LogP4 := by
  have hBridge1 : q11EdgeS002G020082P02LogP4 = N3.frac (71421437504307510061548780156868775427451669561767450892703061834329423026017937890625) (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041) := rfl
  have hBridge2 : q11EdgeS002G020082P02LogP3 = N3.frac (24568092595516760684221934802518878998378577931627472624200640625) (1306709884173266339631758131076275455567066336432581558605119915266336881) := rfl
  have hBridge3 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt4 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge8 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge10 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge9.trans hBridge8
  have hInt11 : (1306709884173266339631758131076275455567066336432581558605119915266336881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24568092595516760684221934802518878998378577931627472624200640625 : Int) * (2907081094172554947025 : Int) * (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 : Int) = (71421437504307510061548780156868775427451669561767450892703061834329423026017937890625 : Int) * 1306709884173266339631758131076275455567066336432581558605119915266336881 * 1093267384736260219857361 := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogP3 * (q11EdgeS002G020082P02LogY ^ 2)) = N3.frac (71421437504307510061548780156868775427451669561767450892703061834329423026017937890625) (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71421437504307510061548780156868775427451669561767450892703061834329423026017937890625 : Int) * 1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 = (71421437504307510061548780156868775427451669561767450892703061834329423026017937890625 : Int) * 1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 := rfl
  have hBridge19 : (q11EdgeS002G020082P02LogP3 * (q11EdgeS002G020082P02LogY ^ 2)) = q11EdgeS002G020082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 3 q11EdgeS002G020082P02LogP3 q11EdgeS002G020082P02LogP4 q11EdgeS002G020082P02LogP3_exact hBridge19
theorem q11EdgeS002G020082P02LogP5_exact : (q11EdgeS002G020082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P02LogP5 := by
  have hBridge1 : q11EdgeS002G020082P02LogP5 = N3.frac (207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625) (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801) := rfl
  have hBridge2 : q11EdgeS002G020082P02LogP4 = N3.frac (71421437504307510061548780156868775427451669561767450892703061834329423026017937890625) (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041) := rfl
  have hBridge3 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt4 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge8 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge10 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge9.trans hBridge8
  have hInt11 : (1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71421437504307510061548780156868775427451669561767450892703061834329423026017937890625 : Int) * (2907081094172554947025 : Int) * (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 : Int) = (207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625 : Int) * 1428583297679128400475663537449771194925487905823931963852677877113671266156088155005498793631041 * 1093267384736260219857361 := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogP4 * (q11EdgeS002G020082P02LogY ^ 2)) = N3.frac (207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625) (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625 : Int) * 1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 = (207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625 : Int) * 1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 := rfl
  have hBridge19 : (q11EdgeS002G020082P02LogP4 * (q11EdgeS002G020082P02LogY ^ 2)) = q11EdgeS002G020082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 4 q11EdgeS002G020082P02LogP4 q11EdgeS002G020082P02LogP5 q11EdgeS002G020082P02LogP4_exact hBridge19
theorem q11EdgeS002G020082P02LogP6_exact : (q11EdgeS002G020082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P02LogP6 := by
  have hBridge1 : q11EdgeS002G020082P02LogP6 = N3.frac (603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625) (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161) := rfl
  have hBridge2 : q11EdgeS002G020082P02LogP5 = N3.frac (207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625) (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801) := rfl
  have hBridge3 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hInt4 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge8 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge10 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge9.trans hBridge8
  have hInt11 : (1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207627910687399028427148365760775775533498379915509966286729081068651691640743030263355517813166537119140625 : Int) * (2907081094172554947025 : Int) * (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 : Int) = (603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625 : Int) * 1561823525731563030621921903796704330488040845330973158391490463679121685787296684610391235338668439933439503064281942801 * 1093267384736260219857361 := rfl
  have hBridge15 : (q11EdgeS002G020082P02LogP5 * (q11EdgeS002G020082P02LogY ^ 2)) = N3.frac (603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625) (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625 : Int) * 1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 = (603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625 : Int) * 1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 := rfl
  have hBridge19 : (q11EdgeS002G020082P02LogP5 * (q11EdgeS002G020082P02LogY ^ 2)) = q11EdgeS002G020082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02LogY ^ 2) 5 q11EdgeS002G020082P02LogP5 q11EdgeS002G020082P02LogP6 q11EdgeS002G020082P02LogP5_exact hBridge19
def q11EdgeS002G020082P02LogPositive : QI := ⟨((352687690511 : Rat) / 274877906944), ((705375381023 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P02LogPositive_exact : logPos q11EdgeS002G020082P02LogArgument q11EdgeS002G020082P02LogK = q11EdgeS002G020082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P02LogArgument q11EdgeS002G020082P02LogK q11EdgeS002G020082P02LogDown q11EdgeS002G020082P02LogUp q11EdgeS002G020082P02LogY q11EdgeS002G020082P02LogH0 q11EdgeS002G020082P02LogP6 q11EdgeS002G020082P02LogPositive
    q11EdgeS002G020082P02LogDown_exact q11EdgeS002G020082P02LogUp_exact q11EdgeS002G020082P02LogY_exact q11EdgeS002G020082P02LogH0_exact q11EdgeS002G020082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P02LogDown = N3.frac (495838459593) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G020082P02LogUp = N3.frac (991676919187) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P02LogY = N3.frac (-53917354295) (1045594273481) := rfl
  have hBridge7 : q11EdgeS002G020082P02LogH0 = N3.frac (154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124) (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299) := rfl
  have hBridge8 : q11EdgeS002G020082P02LogP6 = N3.frac (603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625) (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (495838459593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495838459592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1045594273481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045594273480 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53917354295 : Int) * 1 < (0 : Int) * 1045594273481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53917354294 rfl
  have hBridge16 : q11EdgeS002G020082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082P02LogY) = N3.frac (53917354295) (1045594273481) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53917354295) (1045594273481))
  have hInt18 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53917354295 : Int) * (154757797365578349904663624640917005469597142194231696311065706179482296341378267855280612370399541721577220409191060785124 : Int) * (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 : Int) = (-8344130990473705529391228122563214337594721966605884075322574209103517831518274336566574563819391861707913239003659298698411573507580 : Int) * 1045594273481 * 154620529047424740031570268475873728718316043687766342680757555904233046892942371776428732298528175553410510803363912337299 := rfl
  have hBridge22 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0) = N3.frac (-8344130990473705529391228122563214337594721966605884075322574209103517831518274336566574563819391861707913239003659298698411573507580) (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8344130990473705529391228122563214337594721966605884075322574209103517831518274336566574563819391861707913239003659298698411573507580 : Int) * (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 : Int) = (-16688261980947411058782456245126428675189443933211768150645148418207035663036548673133149127638783723415826478007318597396823147015160 : Int) * 1 * 161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) = N3.frac (-16688261980947411058782456245126428675189443933211768150645148418207035663036548673133149127638783723415826478007318597396823147015160) (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1785342520313715402287490939837645562022824500607711331464622046144219957850546249211557424316318487120058878027795252561500932353942514914992726024230678441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53917354295 : Int) * (603591173781885482704107141121431239152286891702094444419971640883136721384250026430115715753967947507495332124939756660400390625 : Int) * (1785342520313715402287490939837645562022824500607711331464622046144219957850546249211557424316318487120058878027795252561500932353942514914992726024230678441 : Int) = (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375 : Int) * 1045594273481 * 1707490721396111133152659764798861149801431905464561190204767039361669315414836160351675177152737452789770744312326129723619922655105564180808161 := rfl
  have hBridge32 : ((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) = N3.frac (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375) (1785342520313715402287490939837645562022824500607711331464622046144219957850546249211557424316318487120058878027795252561500932353942514914992726024230678441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1045594273481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53917354295 : Int) * (-53917354295 : Int) * (1093267384736260219857361 : Int) = (2907081094172554947025 : Int) * 1045594273481 * 1045594273481 := rfl
  have hBridge37 : (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) = N3.frac (2907081094172554947025) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082P02LogY ^ 2) = (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogY) := pow_two q11EdgeS002G020082P02LogY
  have hBridge39 : (q11EdgeS002G020082P02LogY ^ 2) = N3.frac (2907081094172554947025) (1093267384736260219857361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1093267384736260219857361 - (2907081094172554947025 : Int) * 1) * (1093267384736260219857361 : Int) = (1090360303642087664910336 : Int) * 1 * 1093267384736260219857361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2)) = N3.frac (1090360303642087664910336) (1093267384736260219857361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1785342520313715402287490939837645562022824500607711331464622046144219957850546249211557424316318487120058878027795252561500932353942514914992726024230678441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1093267384736260219857361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1780595158817443883352363224002416427622691508156322141017469704283685455108884028870892499514823775140706346009081741731925800902609724424700756803941564416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1090360303642087664910336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375 : Int) * 1093267384736260219857361 * (1780595158817443883352363224002416427622691508156322141017469704283685455108884028870892499514823775140706346009081741731925800902609724424700756803941564416 : Int) = (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375 : Int) * 1785342520313715402287490939837645562022824500607711331464622046144219957850546249211557424316318487120058878027795252561500932353942514914992726024230678441 * (1090360303642087664910336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))) = N3.frac (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375) (1780595158817443883352363224002416427622691508156322141017469704283685455108884028870892499514823775140706346009081741731925800902609724424700756803941564416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1780595158817443883352363224002416427622691508156322141017469704283685455108884028870892499514823775140706346009081741731925800902609724424700756803941564416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375 : Int) * (890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 : Int) = (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375 : Int) * 1 * 1780595158817443883352363224002416427622691508156322141017469704283685455108884028870892499514823775140706346009081741731925800902609724424700756803941564416 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2)))) = N3.frac (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375) (890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G020082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G020082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G020082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((991676919187 : Int) * 549755813888 - (495838459593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G020082P02LogUp - q11EdgeS002G020082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991676919186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (495838459593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (991676919186 : Int) = (1 : Int) * 1099511627776 * (495838459593 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082P02LogUp - q11EdgeS002G020082P02LogDown) / q11EdgeS002G020082P02LogDown) = N3.frac (1) (991676919186) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3264424457831980452812665910671096783974934431619923925198694457853423334366287386263302915777176921091294967683316526508530634988117828111951387473892868096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16688261980947411058782456245126428675189443933211768150645148418207035663036548673133149127638783723415826478007318597396823147015160 : Int) * 890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 - (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375 : Int) * 161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819) * (3264424457831980452812665910671096783974934431619923925198694457853423334366287386263302915777176921091294967683316526508530634988117828111951387473892868096 : Int) = (-336967007422306165918477889427605315158327293857102166002434663236109498076289687740984039035564653996129746242872638834335065758197877565933165083012714815 : Int) * 161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 * 890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) = N3.frac (-336967007422306165918477889427605315158327293857102166002434663236109498076289687740984039035564653996129746242872638834335065758197877565933165083012714815) (3264424457831980452812665910671096783974934431619923925198694457853423334366287386263302915777176921091294967683316526508530634988117828111951387473892868096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3264424457831980452812665910671096783974934431619923925198694457853423334366287386263302915777176921091294967683316526508530634988117828111951387473892868096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1556598881641378618627865748725460426318614211854898417090747097899161975081580823070193727387035809083602413026483786825433080190714754157996839272448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-336967007422306165918477889427605315158327293857102166002434663236109498076289687740984039035564653996129746242872638834335065758197877565933165083012714815 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3264424457831980452812665910671096783974934431619923925198694457853423334366287386263302915777176921091294967683316526508530634988117828111951387473892868096) * (1556598881641378618627865748725460426318614211854898417090747097899161975081580823070193727387035809083602413026483786825433080190714754157996839272448000000000000000000000 : Int) = (1997225861917507405120977652738651244189745632033634457636350633966501827174398936826616071847624502968500498183881967510476504145711075190546388019285629568181771579288757 : Int) * 3264424457831980452812665910671096783974934431619923925198694457853423334366287386263302915777176921091294967683316526508530634988117828111951387473892868096 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) + ((q11EdgeS002G020082P02LogK : Rat) * L2.lo)) = N3.frac (1997225861917507405120977652738651244189745632033634457636350633966501827174398936826616071847624502968500498183881967510476504145711075190546388019285629568181771579288757) (1556598881641378618627865748725460426318614211854898417090747097899161975081580823070193727387035809083602413026483786825433080190714754157996839272448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16688261980947411058782456245126428675189443933211768150645148418207035663036548673133149127638783723415826478007318597396823147015160 : Int) * 890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 + (32544039166132834624074439379483771738854727799386121753342796735348589297799311507895663104154202877835587990239072065389893857884521484375 : Int) * 161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819) * (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 : Int) = (-1010901022266917781786572013360454215837315532928328243203292403213649920687340885553987565521840788283800947336154604120069412015008194120134621789565488195 : Int) * 161670339734589928047335011870631308555922148997456305082971178584387794678537083603975999708453406923376688155192391571171920522867819 * 890297579408721941676181612001208213811345754078161070508734852141842727554442014435446249757411887570353173004540870865962900451304862212350378401970782208 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) = N3.frac (-1010901022266917781786572013360454215837315532928328243203292403213649920687340885553987565521840788283800947336154604120069412015008194120134621789565488195) (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991676919186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1010901022266917781786572013360454215837315532928328243203292403213649920687340885553987565521840788283800947336154604120069412015008194120134621789565488195 : Int) * 991676919186 + (1 : Int) * 9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288) * (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 : Int) = (-1010901022257042314097423240938277547166166971106157638871685448297804803837129029136908388886074818729074363620944892425628993961515437426243371972877880387 : Int) * 9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 * 991676919186 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) + ((q11EdgeS002G020082P02LogUp - q11EdgeS002G020082P02LogDown) / q11EdgeS002G020082P02LogDown)) = N3.frac (-1010901022257042314097423240938277547166166971106157638871685448297804803837129029136908388886074818729074363620944892425628993961515437426243371972877880387) (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4669796644924135855883597246176381278955842635564695251272241293697485925244742469210581182161107427250807239079451360476299240572144262473990517817344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1010901022257042314097423240938277547166166971106157638871685448297804803837129029136908388886074818729074363620944892425628993961515437426243371972877880387 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288) * (4669796644924135855883597246176381278955842635564695251272241293697485925244742469210581182161107427250807239079451360476299240572144262473990517817344000000000000000000000 : Int) = (5991677585757231546721650387420670549006810761003960204192367631040856816067823142206477600645535055410902482463984200186498850815647560455618631014037924235909616574282209 : Int) * 9793273373495941358437997732013290351924803294859771775596083373560270003098862158789908747331530763273884903049949579525591904964353484335854162421678604288 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) + ((q11EdgeS002G020082P02LogUp - q11EdgeS002G020082P02LogDown) / q11EdgeS002G020082P02LogDown)) + ((q11EdgeS002G020082P02LogK : Rat) * L2.hi)) = N3.frac (5991677585757231546721650387420670549006810761003960204192367631040856816067823142206477600645535055410902482463984200186498850815647560455618631014037924235909616574282209) (4669796644924135855883597246176381278955842635564695251272241293697485925244742469210581182161107427250807239079451360476299240572144262473990517817344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1556598881641378618627865748725460426318614211854898417090747097899161975081580823070193727387035809083602413026483786825433080190714754157996839272448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1410750762044 : Int) * 1556598881641378618627865748725460426318614211854898417090747097899161975081580823070193727387035809083602413026483786825433080190714754157996839272448000000000000000000000 ≤ (1997225861917507405120977652738651244189745632033634457636350633966501827174398936826616071847624502968500498183881967510476504145711075190546388019285629568181771579288757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 830127885110358499424175636084769168340951032125977158273751637673320450183892425015024506710725330197759246307001927275796290320629877772644513832783645795195457405714432 rfl
  have hInt115 : (1997225861917507405120977652738651244189745632033634457636350633966501827174398936826616071847624502968500498183881967510476504145711075190546388019285629568181771579288757 : Int) * 1099511627776 < ((1410750762044 : Int)+1) * 1556598881641378618627865748725460426318614211854898417090747097899161975081580823070193727387035809083602413026483786825433080190714754157996839272448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726470996531020119203690112640691257977663179728921258816995460225841524897688398055169220676310478885843166719481859549636789870084876385352325439664354204804542594285567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) + ((q11EdgeS002G020082P02LogK : Rat) * L2.lo))) = N3.frac (1410750762044) 1099511627776 := root129_rdn_cert (1410750762044 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4669796644924135855883597246176381278955842635564695251272241293697485925244742469210581182161107427250807239079451360476299240572144262473990517817344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1410750762046 : Int)-1) * 4669796644924135855883597246176381278955842635564695251272241293697485925244742469210581182161107427250807239079451360476299240572144262473990517817344000000000000000000000 < (5991677585757231546721650387420670549006810761003960204192367631040856816067823142206477600645535055410902482463984200186498850815647560455618631014037924235909616574282209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2998551598366901994889157640475359913862543463368312602300538256794513135724962665935854206126033158436052148951646440058734403223989188395357465312663551601060436387037183 rfl
  have hInt119 : (5991677585757231546721650387420670549006810761003960204192367631040856816067823142206477600645535055410902482463984200186498850815647560455618631014037924235909616574282209 : Int) * 1099511627776 ≤ (1410750762046 : Int) * 4669796644924135855883597246176381278955842635564695251272241293697485925244742469210581182161107427250807239079451360476299240572144262473990517817344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671245046557233860994439605701021365093299172196382648971703036902972789519779803274726976035074268814755090127804920417564837348155074078633052504680448398939563612962816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) + ((q11EdgeS002G020082P02LogUp - q11EdgeS002G020082P02LogDown) / q11EdgeS002G020082P02LogDown)) + ((q11EdgeS002G020082P02LogK : Rat) * L2.hi))) = N3.frac (1410750762046) 1099511627776 := root129_rup_cert (1410750762046 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082P02LogPositive.lo = N3.frac (352687690511) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G020082P02LogPositive.hi = N3.frac (705375381023) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1410750762044 : Int) * 274877906944 = (352687690511 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) + ((q11EdgeS002G020082P02LogK : Rat) * L2.lo))) = q11EdgeS002G020082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1410750762046 : Int) * 549755813888 = (705375381023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082P02LogY * q11EdgeS002G020082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P02LogY) * q11EdgeS002G020082P02LogP6) / ((1 : Rat) - (q11EdgeS002G020082P02LogY ^ 2))))) + ((q11EdgeS002G020082P02LogUp - q11EdgeS002G020082P02LogDown) / q11EdgeS002G020082P02LogDown)) + ((q11EdgeS002G020082P02LogK : Rat) * L2.hi))) = q11EdgeS002G020082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082P02LogValue : QI := ⟨((352687690511 : Rat) / 274877906944), ((705375381023 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P02LogValue_exact : logI q11EdgeS002G020082P02LogArgument = q11EdgeS002G020082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P02LogArgument q11EdgeS002G020082P02LogK q11EdgeS002G020082P02LogPositive q11EdgeS002G020082P02LogValue q11EdgeS002G020082P02LogK_exact q11EdgeS002G020082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P02LogArgument = N3.frac (5704484770039570168615774320996155574686921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (5704484770039570168615774320996155574686921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5704484770039570168615774320996155574686920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P02LogPositive.lo = N3.frac (352687690511) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G020082P02LogPositive.hi = N3.frac (705375381023) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G020082P02LogValue.lo = N3.frac (352687690511) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G020082P02LogValue.hi = N3.frac (705375381023) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (352687690511 : Int) * 274877906944 = (352687690511 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G020082P02LogPositive.lo = q11EdgeS002G020082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (705375381023 : Int) * 549755813888 = (705375381023 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G020082P02LogPositive.hi = q11EdgeS002G020082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P02AtanMagnitude : Rat := ((2378151675884372125661 : Rat) / 221086807675000000000)
def q11EdgeS002G020082P02AtanReduced : Rat := ((221086807675000000000 : Rat) / 2378151675884372125661)
def q11EdgeS002G020082P02AtanRatio : Rat := ((221086807675000000000 : Rat) / 2378151675884372125661)
def q11EdgeS002G020082P02AtanDown : Rat := ((25554248521 : Rat) / 274877906944)
def q11EdgeS002G020082P02AtanUp : Rat := ((102216994085 : Rat) / 1099511627776)
def q11EdgeS002G020082P02AtanIndex : Nat := 0
theorem q11EdgeS002G020082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P02AtanArgument = q11EdgeS002G020082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P02AtanArgument = N3.frac (2378151675884372125661) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (2378151675884372125661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378151675884372125661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P02AtanMagnitude = N3.frac (2378151675884372125661) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2378151675884372125661 : Int) * 221086807675000000000 = (2378151675884372125661 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082P02AtanArgument = q11EdgeS002G020082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P02AtanMagnitude = q11EdgeS002G020082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P02AtanMagnitude = N3.frac (2378151675884372125661) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (2378151675884372125661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157064868209372125660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (2378151675884372125661 : Int) = (221086807675000000000 : Int) * 1 * (2378151675884372125661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P02AtanMagnitude) = N3.frac (221086807675000000000) (2378151675884372125661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P02AtanReduced = N3.frac (221086807675000000000) (2378151675884372125661) := rfl
  have hInt14 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 2378151675884372125661 = (221086807675000000000 : Int) * 2378151675884372125661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P02AtanMagnitude) = q11EdgeS002G020082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P02AtanIndex_exact : atIdx q11EdgeS002G020082P02AtanReduced = q11EdgeS002G020082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P02AtanReduced = N3.frac (221086807675000000000) (2378151675884372125661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2378151675884372125661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378151675884372125660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 2378151675884372125661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 609457214484372125660 rfl
  have hBridge13 : q11EdgeS002G020082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082P02AtanIndex]
theorem q11EdgeS002G020082P02AtanRatio_exact : (q11EdgeS002G020082P02AtanReduced - (q11EdgeS002G020082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P02AtanReduced * ((q11EdgeS002G020082P02AtanIndex : Rat) / 4)) = q11EdgeS002G020082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P02AtanReduced = N3.frac (221086807675000000000) (2378151675884372125661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 2378151675884372125661) * (2378151675884372125661 : Int) = (221086807675000000000 : Int) * 2378151675884372125661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082P02AtanReduced - ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (2378151675884372125661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2378151675884372125661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082P02AtanReduced * ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P02AtanReduced * ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (2378151675884372125661 : Int) = (221086807675000000000 : Int) * 2378151675884372125661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P02AtanReduced - ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P02AtanReduced * ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (2378151675884372125661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P02AtanRatio = N3.frac (221086807675000000000) (2378151675884372125661) := rfl
  have hInt35 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2378151675884372125661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 2378151675884372125661 = (221086807675000000000 : Int) * 2378151675884372125661 := rfl
  have hBridge38 : ((q11EdgeS002G020082P02AtanReduced - ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P02AtanReduced * ((q11EdgeS002G020082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P02AtanDown_exact : rdn q11EdgeS002G020082P02AtanRatio = q11EdgeS002G020082P02AtanDown := by
  have hBridge1 : q11EdgeS002G020082P02AtanRatio = N3.frac (221086807675000000000) (2378151675884372125661) := rfl
  have hInt2 : 0 < (2378151675884372125661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102216994084 : Int) * 2378151675884372125661 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1811148944055058410476 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((102216994084 : Int)+1) * 2378151675884372125661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567002731829313715184 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P02AtanRatio) = N3.frac (102216994084) 1099511627776 := root129_rdn_cert (102216994084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102216994084 : Int) * 274877906944 = (25554248521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P02AtanRatio) = q11EdgeS002G020082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P02AtanUp_exact : rup q11EdgeS002G020082P02AtanRatio = q11EdgeS002G020082P02AtanUp := by
  have hBridge1 : q11EdgeS002G020082P02AtanRatio = N3.frac (221086807675000000000) (2378151675884372125661) := rfl
  have hInt2 : 0 < (2378151675884372125661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102216994085 : Int)-1) * 2378151675884372125661 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1811148944055058410475 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (102216994085 : Int) * 2378151675884372125661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 567002731829313715185 rfl
  have hBridge5 : (rup q11EdgeS002G020082P02AtanRatio) = N3.frac (102216994085) 1099511627776 := root129_rup_cert (102216994085 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P02AtanUp = N3.frac (102216994085) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102216994085 : Int) * 1099511627776 = (102216994085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P02AtanRatio) = q11EdgeS002G020082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P02AtanH0 : Rat := ((8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G020082P02AtanH1 : Rat := ((37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G020082P02AtanH2 : Rat := ((297098804745700397832112788211235492955901274221335070138334856124959733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G020082P02AtanH3 : Rat := ((561417712613082855812729213910043391335401892255 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G020082P02AtanH4 : Rat := ((825259324427800281423527 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G020082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P02AtanP1 : Rat := ((653019617473030687441 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G020082P02AtanP2 : Rat := ((426434620804623325907695091454905035128481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G020082P02AtanP3 : Rat := ((278470172955092017941362358379842853233707302029974621188107121 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G020082P02AtanP4 : Rat := ((181846485820782885100586919395636262551360825724408784560198106958786532620177367361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G020082P02AtanP5 : Rat := ((118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G020082P02AtanP6 : Rat := ((77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G020082P02AtanH6_exact : hsum (-q11EdgeS002G020082P02AtanDown ^ 2) 6 0 = q11EdgeS002G020082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge8 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (-653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P02AtanH5_exact : hsum (-q11EdgeS002G020082P02AtanDown ^ 2) 5 1 = q11EdgeS002G020082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge8 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (-653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-653019617473030687441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH6)) = q11EdgeS002G020082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P02AtanDown ^ 2) 5 0 q11EdgeS002G020082P02AtanH6 q11EdgeS002G020082P02AtanH5 q11EdgeS002G020082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec0376a5113bbf9f : q11EdgeS002G020082P02AtanH4 = N3.frac (825259324427800281423527) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanH4_exact : hsum (-q11EdgeS002G020082P02AtanDown ^ 2) 4 2 = q11EdgeS002G020082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge8 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (-653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P02AtanH4 = N3.frac (825259324427800281423527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ec0376a5113bbf9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-653019617473030687441 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-653019617473030687441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH5) = N3.frac (-653019617473030687441) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-653019617473030687441 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825259324427800281423527 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH5)) = N3.frac (825259324427800281423527) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825259324427800281423527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825259324427800281423527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH5)) = q11EdgeS002G020082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P02AtanDown ^ 2) 4 1 q11EdgeS002G020082P02AtanH5 q11EdgeS002G020082P02AtanH4 q11EdgeS002G020082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70bbc771eb95e47c : q11EdgeS002G020082P02AtanH3 = N3.frac (561417712613082855812729213910043391335401892255) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanH3_exact : hsum (-q11EdgeS002G020082P02AtanDown ^ 2) 3 3 = q11EdgeS002G020082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge8 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (-653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P02AtanH3 = N3.frac (561417712613082855812729213910043391335401892255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_70bbc771eb95e47c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P02AtanH4 = N3.frac (825259324427800281423527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ec0376a5113bbf9f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-653019617473030687441 : Int) * (825259324427800281423527 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-538910528353893869478861427422383238880824407 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH4) = N3.frac (-538910528353893869478861427422383238880824407) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-538910528353893869478861427422383238880824407 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561417712613082855812729213910043391335401892255 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH4)) = N3.frac (561417712613082855812729213910043391335401892255) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561417712613082855812729213910043391335401892255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561417712613082855812729213910043391335401892255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH4)) = q11EdgeS002G020082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P02AtanDown ^ 2) 3 2 q11EdgeS002G020082P02AtanH4 q11EdgeS002G020082P02AtanH3 q11EdgeS002G020082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1df099bbd9a8510d : q11EdgeS002G020082P02AtanH2 = N3.frac (297098804745700397832112788211235492955901274221335070138334856124959733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanH2_exact : hsum (-q11EdgeS002G020082P02AtanDown ^ 2) 2 4 = q11EdgeS002G020082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge8 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (-653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P02AtanH2 = N3.frac (297098804745700397832112788211235492955901274221335070138334856124959733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1df099bbd9a8510d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P02AtanH3 = N3.frac (561417712613082855812729213910043391335401892255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_70bbc771eb95e47c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-653019617473030687441 : Int) * (561417712613082855812729213910043391335401892255 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-366616779933179242231015014727634390677476627158959506428394863669455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH3) = N3.frac (-366616779933179242231015014727634390677476627158959506428394863669455) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-366616779933179242231015014727634390677476627158959506428394863669455 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297098804745700397832112788211235492955901274221335070138334856124959733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH3)) = N3.frac (297098804745700397832112788211235492955901274221335070138334856124959733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297098804745700397832112788211235492955901274221335070138334856124959733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297098804745700397832112788211235492955901274221335070138334856124959733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH3)) = q11EdgeS002G020082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P02AtanDown ^ 2) 2 3 q11EdgeS002G020082P02AtanH3 q11EdgeS002G020082P02AtanH2 q11EdgeS002G020082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9bc157ed1c459194 : q11EdgeS002G020082P02AtanH1 = N3.frac (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanH1_exact : hsum (-q11EdgeS002G020082P02AtanDown ^ 2) 1 5 = q11EdgeS002G020082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge8 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (-653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P02AtanH1 = N3.frac (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bc157ed1c459194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P02AtanH2 = N3.frac (297098804745700397832112788211235492955901274221335070138334856124959733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1df099bbd9a8510d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-653019617473030687441 : Int) * (297098804745700397832112788211235492955901274221335070138334856124959733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-194011347826731908035832015634054615019876813934696693573049544980809796943923792899433813253 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH2) = N3.frac (-194011347826731908035832015634054615019876813934696693573049544980809796943923792899433813253) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-194011347826731908035832015634054615019876813934696693573049544980809796943923792899433813253 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH2)) = N3.frac (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH2)) = q11EdgeS002G020082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P02AtanDown ^ 2) 1 4 q11EdgeS002G020082P02AtanH2 q11EdgeS002G020082P02AtanH1 q11EdgeS002G020082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58a6a39a12e0ac4e : q11EdgeS002G020082P02AtanH0 = N3.frac (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanH0_exact : hsum (-q11EdgeS002G020082P02AtanDown ^ 2) 0 6 = q11EdgeS002G020082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge8 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (-653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P02AtanH0 = N3.frac (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58a6a39a12e0ac4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P02AtanH1 = N3.frac (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bc157ed1c459194
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-653019617473030687441 : Int) * (37450413494834570966205044306171253801211259101011805218182825959088156622682538537369749695227 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-24455854694603697851121838383000254580786821618490339607077132324794818863227695697009932191201989634390328046544107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH1) = N3.frac (-24455854694603697851121838383000254580786821618490339607077132324794818863227695697009932191201989634390328046544107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-24455854694603697851121838383000254580786821618490339607077132324794818863227695697009932191201989634390328046544107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH1)) = N3.frac (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P02AtanDown ^ 2)) * q11EdgeS002G020082P02AtanH1)) = q11EdgeS002G020082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P02AtanDown ^ 2) 0 5 q11EdgeS002G020082P02AtanH1 q11EdgeS002G020082P02AtanH0 q11EdgeS002G020082P02AtanH1_exact hBridge33
theorem q11EdgeS002G020082P02AtanP0_exact : (q11EdgeS002G020082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6cd8f39e75480965 : q11EdgeS002G020082P02AtanP1 = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanP1_exact : (q11EdgeS002G020082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P02AtanP1 = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6cd8f39e75480965
  have hBridge2 : q11EdgeS002G020082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge10 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (653019617473030687441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02AtanP0 * (q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (653019617473030687441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (653019617473030687441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P02AtanP0 * (q11EdgeS002G020082P02AtanDown ^ 2)) = q11EdgeS002G020082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02AtanDown ^ 2) 0 q11EdgeS002G020082P02AtanP0 q11EdgeS002G020082P02AtanP1 q11EdgeS002G020082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_10e5c2dadf7f20da : q11EdgeS002G020082P02AtanP2 = N3.frac (426434620804623325907695091454905035128481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanP2_exact : (q11EdgeS002G020082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P02AtanP2 = N3.frac (426434620804623325907695091454905035128481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_10e5c2dadf7f20da
  have hBridge2 : q11EdgeS002G020082P02AtanP1 = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6cd8f39e75480965
  have hBridge3 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge10 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (653019617473030687441 : Int) * (653019617473030687441 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (426434620804623325907695091454905035128481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02AtanP1 * (q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (426434620804623325907695091454905035128481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426434620804623325907695091454905035128481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (426434620804623325907695091454905035128481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P02AtanP1 * (q11EdgeS002G020082P02AtanDown ^ 2)) = q11EdgeS002G020082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02AtanDown ^ 2) 1 q11EdgeS002G020082P02AtanP1 q11EdgeS002G020082P02AtanP2 q11EdgeS002G020082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b9bec395c36a3b9 : q11EdgeS002G020082P02AtanP3 = N3.frac (278470172955092017941362358379842853233707302029974621188107121) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanP3_exact : (q11EdgeS002G020082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P02AtanP3 = N3.frac (278470172955092017941362358379842853233707302029974621188107121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b9bec395c36a3b9
  have hBridge2 : q11EdgeS002G020082P02AtanP2 = N3.frac (426434620804623325907695091454905035128481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_10e5c2dadf7f20da
  have hBridge3 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge10 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426434620804623325907695091454905035128481 : Int) * (653019617473030687441 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (278470172955092017941362358379842853233707302029974621188107121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02AtanP2 * (q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (278470172955092017941362358379842853233707302029974621188107121) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278470172955092017941362358379842853233707302029974621188107121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (278470172955092017941362358379842853233707302029974621188107121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P02AtanP2 * (q11EdgeS002G020082P02AtanDown ^ 2)) = q11EdgeS002G020082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02AtanDown ^ 2) 2 q11EdgeS002G020082P02AtanP2 q11EdgeS002G020082P02AtanP3 q11EdgeS002G020082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cafe157bc824a1b6 : q11EdgeS002G020082P02AtanP4 = N3.frac (181846485820782885100586919395636262551360825724408784560198106958786532620177367361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanP4_exact : (q11EdgeS002G020082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P02AtanP4 = N3.frac (181846485820782885100586919395636262551360825724408784560198106958786532620177367361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cafe157bc824a1b6
  have hBridge2 : q11EdgeS002G020082P02AtanP3 = N3.frac (278470172955092017941362358379842853233707302029974621188107121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b9bec395c36a3b9
  have hBridge3 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge10 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278470172955092017941362358379842853233707302029974621188107121 : Int) * (653019617473030687441 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (181846485820782885100586919395636262551360825724408784560198106958786532620177367361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02AtanP3 * (q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (181846485820782885100586919395636262551360825724408784560198106958786532620177367361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181846485820782885100586919395636262551360825724408784560198106958786532620177367361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (181846485820782885100586919395636262551360825724408784560198106958786532620177367361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P02AtanP3 * (q11EdgeS002G020082P02AtanDown ^ 2)) = q11EdgeS002G020082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02AtanDown ^ 2) 3 q11EdgeS002G020082P02AtanP3 q11EdgeS002G020082P02AtanP4 q11EdgeS002G020082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_076ef523bf0fb176 : q11EdgeS002G020082P02AtanP5 = N3.frac (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanP5_exact : (q11EdgeS002G020082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P02AtanP5 = N3.frac (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_076ef523bf0fb176
  have hBridge2 : q11EdgeS002G020082P02AtanP4 = N3.frac (181846485820782885100586919395636262551360825724408784560198106958786532620177367361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cafe157bc824a1b6
  have hBridge3 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge10 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181846485820782885100586919395636262551360825724408784560198106958786532620177367361 : Int) * (653019617473030687441 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02AtanP4 * (q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P02AtanP4 * (q11EdgeS002G020082P02AtanDown ^ 2)) = q11EdgeS002G020082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02AtanDown ^ 2) 4 q11EdgeS002G020082P02AtanP4 q11EdgeS002G020082P02AtanP5 q11EdgeS002G020082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0211a39a39c3ce65 : q11EdgeS002G020082P02AtanP6 = N3.frac (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanP6_exact : (q11EdgeS002G020082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P02AtanP6 = N3.frac (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0211a39a39c3ce65
  have hBridge2 : q11EdgeS002G020082P02AtanP5 = N3.frac (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_076ef523bf0fb176
  have hBridge3 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25554248521 : Int) * (25554248521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (653019617473030687441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P02AtanDown ^ 2) = (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanDown) := pow_two q11EdgeS002G020082P02AtanDown
  have hBridge10 : (q11EdgeS002G020082P02AtanDown ^ 2) = N3.frac (653019617473030687441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118749322609502538465075263842886210556891366773615348007390565424161593698247870286643791767123426013201 : Int) * (653019617473030687441 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P02AtanP5 * (q11EdgeS002G020082P02AtanDown ^ 2)) = N3.frac (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P02AtanP5 * (q11EdgeS002G020082P02AtanDown ^ 2)) = q11EdgeS002G020082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P02AtanDown ^ 2) 5 q11EdgeS002G020082P02AtanP5 q11EdgeS002G020082P02AtanP6 q11EdgeS002G020082P02AtanP5_exact hBridge19
def q11EdgeS002G020082P02AtanSeries : QI := ⟨((213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Rat) / (45045 * 2 ^ 494)), ((213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G020082P02AtanShifted : QI := ⟨((213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Rat) / (45045 * 2 ^ 494)), ((213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G020082P02AtanPositive : QI := ⟨((64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563 : Rat) / (859165191650390625 * 2 ^ 494)), ((64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G020082P02AtanValue : QI := ⟨((1625184789417 : Rat) / 1099511627776), ((1625184789419 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1649f5eb8a331086 : q11EdgeS002G020082P02AtanSeries.lo = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1246960ffdf321ac : q11EdgeS002G020082P02AtanSeries.hi = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanSeries_exact : atser q11EdgeS002G020082P02AtanRatio = q11EdgeS002G020082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P02AtanRatio q11EdgeS002G020082P02AtanDown q11EdgeS002G020082P02AtanUp q11EdgeS002G020082P02AtanH0 q11EdgeS002G020082P02AtanP6 q11EdgeS002G020082P02AtanSeries
    q11EdgeS002G020082P02AtanDown_exact q11EdgeS002G020082P02AtanUp_exact q11EdgeS002G020082P02AtanH0_exact q11EdgeS002G020082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P02AtanDown = N3.frac (25554248521) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G020082P02AtanUp = N3.frac (102216994085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P02AtanH0 = N3.frac (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58a6a39a12e0ac4e
  have hBridge7 : q11EdgeS002G020082P02AtanP6 = N3.frac (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0211a39a39c3ce65
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25554248521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25554248521 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25554248521 : Int) * (8508541112212075706558057783304351110081794214141682954420475158032169302276636977337392103632312553827795046104275733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (217429374132613130662651278109637752847672397985756458922450337719260803663124352410977962682243101806463664445601314961791440893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanH0) = N3.frac (217429374132613130662651278109637752847672397985756458922450337719260803663124352410977962682243101806463664445601314961791440893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25554248521 : Int) * (77545637225638861936117286440024598417847472638378614925989234491543855174108282243802132714100003387165604354136570970908641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1981620485383284430911148363492531949322897717672874688310488919967456748089594769022531211325935727402571635448765628965353673300369961 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanP6) = N3.frac (1981620485383284430911148363492531949322897717672874688310488919967456748089594769022531211325935727402571635448765628965353673300369961) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1981620485383284430911148363492531949322897717672874688310488919967456748089594769022531211325935727402571635448765628965353673300369961 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1981620485383284430911148363492531949322897717672874688310488919967456748089594769022531211325935727402571635448765628965353673300369961 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanP6) / (13 : Rat)) = N3.frac (1981620485383284430911148363492531949322897717672874688310488919967456748089594769022531211325935727402571635448765628965353673300369961) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((217429374132613130662651278109637752847672397985756458922450337719260803663124352410977962682243101806463664445601314961791440893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1981620485383284430911148363492531949322897717672874688310488919967456748089594769022531211325935727402571635448765628965353673300369961 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanH0) - ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanP6) / (13 : Rat))) = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((217429374132613130662651278109637752847672397985756458922450337719260803663124352410977962682243101806463664445601314961791440893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1981620485383284430911148363492531949322897717672874688310488919967456748089594769022531211325935727402571635448765628965353673300369961 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213570487269403575370894676017298669026903681590232097144077692061274571737678207190341331392492205284345608880428051666717816418373003118684347300584689 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanH0) + ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanP6) / (13 : Rat))) = N3.frac (213570487269403575370894676017298669026903681590232097144077692061274571737678207190341331392492205284345608880428051666717816418373003118684347300584689) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((102216994085 : Int) * 274877906944 - (25554248521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G020082P02AtanUp - q11EdgeS002G020082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((213570487269403575370894676017298669026903681590232097144077692061274571737678207190341331392492205284345608880428051666717816418373003118684347300584689 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanH0) + ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P02AtanUp - q11EdgeS002G020082P02AtanDown)) = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082P02AtanSeries.lo = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1649f5eb8a331086
  have hBridge52 : q11EdgeS002G020082P02AtanSeries.hi = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1246960ffdf321ac
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanH0) - ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanP6) / (13 : Rat))) = q11EdgeS002G020082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanH0) + ((q11EdgeS002G020082P02AtanDown * q11EdgeS002G020082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P02AtanUp - q11EdgeS002G020082P02AtanDown)) = q11EdgeS002G020082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fa66644ac45ab58 : q11EdgeS002G020082P02AtanShifted.lo = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2364ab2f18b12b6d : q11EdgeS002G020082P02AtanShifted.hi = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanShifted_exact : atanS q11EdgeS002G020082P02AtanReduced = q11EdgeS002G020082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P02AtanReduced q11EdgeS002G020082P02AtanRatio q11EdgeS002G020082P02AtanIndex q11EdgeS002G020082P02AtanSeries q11EdgeS002G020082P02AtanShifted
    q11EdgeS002G020082P02AtanIndex_exact q11EdgeS002G020082P02AtanRatio_exact q11EdgeS002G020082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P02AtanSeries.lo = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1649f5eb8a331086
  have hBridge5 : q11EdgeS002G020082P02AtanSeries.hi = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1246960ffdf321ac
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082P02AtanSeries.lo) = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082P02AtanSeries.hi) = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082P02AtanShifted.lo = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fa66644ac45ab58
  have hBridge17 : q11EdgeS002G020082P02AtanShifted.hi = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2364ab2f18b12b6d
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082P02AtanSeries.lo) = q11EdgeS002G020082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082P02AtanSeries.hi) = q11EdgeS002G020082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6244bf734c9d20d1 : q11EdgeS002G020082P02AtanPositive.lo = N3.frac (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2260c34e95119f5e : q11EdgeS002G020082P02AtanPositive.hi = N3.frac (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P02AtanPositive_exact : atanP q11EdgeS002G020082P02AtanMagnitude = q11EdgeS002G020082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P02AtanMagnitude q11EdgeS002G020082P02AtanReduced q11EdgeS002G020082P02AtanShifted q11EdgeS002G020082P02AtanPositive
    q11EdgeS002G020082P02AtanReduced_exact q11EdgeS002G020082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P02AtanMagnitude = N3.frac (2378151675884372125661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (2378151675884372125661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157064868209372125660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P02AtanShifted.lo = N3.frac (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fa66644ac45ab58
  have hBridge24 : q11EdgeS002G020082P02AtanShifted.hi = N3.frac (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2364ab2f18b12b6d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (213570487271498964192391995209925503646187852102229522749975947550898874203092088581257683997690814940627303588311862725006089057414031351027447920073969 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P02AtanShifted.hi) = N3.frac (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (213570487269389842740930969856192454768744678343823289462894219039684580049462832715077070500742879143051120145837151845284156472564273217728375736754959 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P02AtanShifted.lo) = N3.frac (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P02AtanPositive.lo = N3.frac (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6244bf734c9d20d1
  have hBridge46 : q11EdgeS002G020082P02AtanPositive.hi = N3.frac (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2260c34e95119f5e
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P02AtanShifted.hi) = q11EdgeS002G020082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P02AtanShifted.lo) = q11EdgeS002G020082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P02AtanValue_exact : atanI q11EdgeS002G020082P02AtanArgument = q11EdgeS002G020082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P02AtanArgument q11EdgeS002G020082P02AtanMagnitude q11EdgeS002G020082P02AtanPositive q11EdgeS002G020082P02AtanValue
    q11EdgeS002G020082P02AtanMagnitude_exact q11EdgeS002G020082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P02AtanArgument = N3.frac (2378151675884372125661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (2378151675884372125661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378151675884372125661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P02AtanPositive.lo = N3.frac (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6244bf734c9d20d1
  have hBridge10 : q11EdgeS002G020082P02AtanPositive.hi = N3.frac (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2260c34e95119f5e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625184789417 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23009666879658091388086191170074857056586084117461027625889737594843521035329268614542260492171131092161567989765877362754946938799465433868135771291384978296052645888 rfl
  have hInt13 : (64952736675509523031537711198693142037373276235096626318359185046991301653638220684792270571335155176719016084172300019771427647746450587393427208930675812195196508563 : Int) * 1099511627776 < ((1625184789417 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20933821698149368006471323584935510519178166925146355339876114044633000831900838372432485886733555108117933295347798052346757456348516069763689534308615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P02AtanPositive.lo) = N3.frac (1625184789417) 1099511627776 := root129_rdn_cert (1625184789417 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625184789419 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23297661245176437701554100149466339236386258104477069123058423963909141243801965484946258078867498583780581373077299610285747895578579664660248358186226466087675887615 rfl
  have hInt17 : (64952736675549751330926225664472900634040948562259248218628938929142477418748369673103266566767267011503899418469981846153263626630853767731628605496698350633765791341 : Int) * 1099511627776 ≤ (1625184789419 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20645827332631021693003414605544028339377992938130313842707427675567380623428141502028488300037187616498919912036375804815956499569401838971576947413773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G020082P02AtanPositive.hi) = N3.frac (1625184789419) 1099511627776 := root129_rup_cert (1625184789419 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P02AtanValue.lo = N3.frac (1625184789417) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082P02AtanValue.hi = N3.frac (1625184789419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625184789417 : Int) * 1099511627776 = (1625184789417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P02AtanPositive.lo) = q11EdgeS002G020082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625184789419 : Int) * 1099511627776 = (1625184789419 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P02AtanPositive.hi) = q11EdgeS002G020082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P02 : EV := ⟨⟨((-229832516095 : Rat) / 549755813888), ((-459665032187 : Rat) / 1099511627776)⟩, ⟨((352687690511 : Rat) / 549755813888), ((705375381023 : Rat) / 1099511627776)⟩, ⟨((1625184789417 : Rat) / 1099511627776), ((1625184789419 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082P02AtU_exact : edge q11EdgeS002G020082P02U q11EdgeS002G020082Y = q11EdgeS002G020082P02 := by
  refine q11Edge082_exact q11EdgeS002G020082P02U q11EdgeS002G020082Y q11EdgeS002G020082P02LogArgument q11EdgeS002G020082P02AtanArgument q11EdgeS002G020082P02LogValue q11EdgeS002G020082P02AtanValue q11EdgeS002G020082P02
    q11EdgeS002G020082P02LogArgument_exact q11EdgeS002G020082P02AtanArgument_exact q11EdgeS002G020082P02LogValue_exact q11EdgeS002G020082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P02U = N3.frac (2378151675884372125661) (1257456665819175445000) := rfl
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
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (2378151675884372125661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378151675884372125661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P02LogValue.lo = N3.frac (352687690511) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G020082P02LogValue.hi = N3.frac (705375381023) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (352687690511 : Int) * (549755813888 : Int) = (352687690511 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.lo) = N3.frac (352687690511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (705375381023 : Int) * (1099511627776 : Int) = (705375381023 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.hi) = N3.frac (705375381023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P02AtanValue.lo = N3.frac (1625184789417) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082P02AtanValue.hi = N3.frac (1625184789419) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((352687690511 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197068123377 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.lo) - (1 : Rat)) = N3.frac (-197068123377) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2378151675884372125661 : Int) * (-197068123377 : Int) * (691294112746311627003039580160000 : Int) = (-468657887872400761645941695677197 : Int) * 1257456665819175445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.lo) - (1 : Rat))) = N3.frac (-468657887872400761645941695677197) (691294112746311627003039580160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1625184789417 : Int) * (4320588204664447668768997376 : Int) = (1122834115544286419923359375 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.lo) = N3.frac (1122834115544286419923359375) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-468657887872400761645941695677197 : Int) * 4320588204664447668768997376 + (1122834115544286419923359375 : Int) * 691294112746311627003039580160000) * (691294112746311627003039580160000 : Int) = (-289004429385314934458204195677197 : Int) * 691294112746311627003039580160000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.lo)) = N3.frac (-289004429385314934458204195677197) (691294112746311627003039580160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((705375381023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-394136246753 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.hi) - (1 : Rat)) = N3.frac (-394136246753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2378151675884372125661 : Int) * (-394136246753 : Int) * (1382588225492623254006079160320000 : Int) = (-937315775742423371615999019228733 : Int) * 1257456665819175445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.hi) - (1 : Rat))) = N3.frac (-937315775742423371615999019228733) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1625184789419 : Int) * (4320588204664447668768997376 : Int) = (1122834115545668212471328125 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.hi) = N3.frac (1122834115545668212471328125) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-937315775742423371615999019228733 : Int) * 4320588204664447668768997376 + (1122834115545668212471328125 : Int) * 1382588225492623254006079160320000) * (1382588225492623254006079160320000 : Int) = (-578008858767809543625174019228733 : Int) * 1382588225492623254006079160320000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.hi)) = N3.frac (-578008858767809543625174019228733) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691294112746311627003039580160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-459665032190 : Int) * 691294112746311627003039580160000 ≤ (-289004429385314934458204195677197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369152633580614015262789235376128 rfl
  have hInt80 : (-289004429385314934458204195677197 : Int) * 1099511627776 < ((-459665032190 : Int)+1) * 691294112746311627003039580160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322141479165697611740250344783871 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.lo))) = N3.frac (-459665032190) 1099511627776 := root129_rdn_cert (-459665032190 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382588225492623254006079160320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-459665032187 : Int)-1) * 1382588225492623254006079160320000 < (-578008858767809543625174019228733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074109267998907282720267480072191 rfl
  have hInt84 : (-578008858767809543625174019228733 : Int) * 1099511627776 ≤ (-459665032187 : Int) * 1382588225492623254006079160320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308478957493715971285811680247808 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.hi))) = N3.frac (-459665032187) 1099511627776 := root129_rup_cert (-459665032187 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P02.g.lo = N3.frac (-229832516095) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-459665032190 : Int) * 549755813888 = (-229832516095 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.lo))) = q11EdgeS002G020082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P02.g.hi = N3.frac (-459665032187) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-459665032187 : Int) * 1099511627776 = (-459665032187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P02AtanValue.hi))) = q11EdgeS002G020082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P02.l.lo = N3.frac (352687690511) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (352687690511 : Int) * 549755813888 = (352687690511 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.lo) = q11EdgeS002G020082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P02.l.hi = N3.frac (705375381023) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (705375381023 : Int) * 1099511627776 = (705375381023 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P02LogValue.hi) = q11EdgeS002G020082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P02.a.lo = N3.frac (1625184789417) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1625184789417 : Int) * 1099511627776 = (1625184789417 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082P02AtanValue.lo = q11EdgeS002G020082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P02.a.hi = N3.frac (1625184789419) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1625184789419 : Int) * 1099511627776 = (1625184789419 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082P02AtanValue.hi = q11EdgeS002G020082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P02_exact : edge (q11EdgeS002G020082X - pinnedEdge 2) q11EdgeS002G020082Y = q11EdgeS002G020082P02 := by
  rw [q11EdgeS002G020082P02U_exact]
  exact q11EdgeS002G020082P02AtU_exact

end Li2Lean.P0.Q11Data
end
