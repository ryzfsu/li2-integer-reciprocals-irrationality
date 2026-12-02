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
def q11EdgeS002G020082F04U : Rat := ((8665435004980249350661 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082F04LogArgument : Rat := ((75138643202064976527598713664759312141136921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082F04AtanArgument : Rat := ((8665435004980249350661 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082F04U_exact : q11EdgeS002G020082X + frequencyEdge 4 = q11EdgeS002G020082F04U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 2 + (9 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (8665435004980249350661 : Int) * 1257456665819175445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G020082X + frequencyEdge 4) = N3.frac (8665435004980249350661) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082F04U = N3.frac (8665435004980249350661) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8665435004980249350661 : Int) * 1257456665819175445000 = (8665435004980249350661 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X + frequencyEdge 4) = q11EdgeS002G020082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082F04LogArgument_exact : q11EdgeS002G020082F04U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082F04LogArgument := by
  have hBridge1 : q11EdgeS002G020082F04U = N3.frac (8665435004980249350661) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8665435004980249350661 : Int) * (8665435004980249350661 : Int) * (1581197266413077471910230259690948025000000 : Int) = (75089763825537054088693088664759312141136921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082F04U * q11EdgeS002G020082F04U) = N3.frac (75089763825537054088693088664759312141136921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04U ^ 2) = (q11EdgeS002G020082F04U * q11EdgeS002G020082F04U) := pow_two q11EdgeS002G020082F04U
  have hBridge8 : (q11EdgeS002G020082F04U ^ 2) = N3.frac (75089763825537054088693088664759312141136921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((75089763825537054088693088664759312141136921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (75138643202064976527598713664759312141136921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082F04U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (75138643202064976527598713664759312141136921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082F04LogArgument = N3.frac (75138643202064976527598713664759312141136921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75138643202064976527598713664759312141136921 : Int) * 1581197266413077471910230259690948025000000 = (75138643202064976527598713664759312141136921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082F04U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082F04AtanArgument_exact : q11EdgeS002G020082F04U / q11EdgeS002G020082Y = q11EdgeS002G020082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G020082F04U = N3.frac (8665435004980249350661) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8665435004980249350661 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (8665435004980249350661 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082F04U / q11EdgeS002G020082Y) = N3.frac (8665435004980249350661) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082F04AtanArgument = N3.frac (8665435004980249350661) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8665435004980249350661 : Int) * 221086807675000000000 = (8665435004980249350661 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082F04U / q11EdgeS002G020082Y) = q11EdgeS002G020082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082F04LogK : Int := 6
def q11EdgeS002G020082F04LogDown : Rat := ((816389003633 : Rat) / 1099511627776)
def q11EdgeS002G020082F04LogUp : Rat := ((408194501817 : Rat) / 549755813888)
def q11EdgeS002G020082F04LogY : Rat := ((-283122624143 : Rat) / 1915900631409)
theorem q11EdgeS002G020082F04LogK_exact : logRed q11EdgeS002G020082F04LogArgument = q11EdgeS002G020082F04LogK := by
  have hBridge1 : q11EdgeS002G020082F04LogArgument = N3.frac (75138643202064976527598713664759312141136921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (286894137790636364275164401666230031821481 : Int) * 75138643202064976527598713664759312141136921 + (-13633236481059731908940488853545443113130234 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082F04LogArgument.num = (75138643202064976527598713664759312141136921 : Int) ∧ q11EdgeS002G020082F04LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (286894137790636364275164401666230031821481) (-13633236481059731908940488853545443113130234) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75138643202064976527598713664759312141136921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75138643202064976527598713664759312141136921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75138643202064976527598713664759312141136921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50598312525218479101127368310110336800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75138643202064976527598713664759312141136921 : Int) * 1 * (50598312525218479101127368310110336800000000 : Int) = (75138643202064976527598713664759312141136921 : Int) * 1581197266413077471910230259690948025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082F04LogArgument / pow2z (5 : Int)) = N3.frac (75138643202064976527598713664759312141136921) (50598312525218479101127368310110336800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50598312525218479101127368310110336800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50598312525218479101127368310110336799999999 rfl
  have hInt41 : (4 : Int) * 50598312525218479101127368310110336800000000 < (75138643202064976527598713664759312141136921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23022679505321013178286667753836589223410762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G020082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75138643202064976527598713664759312141136921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G020082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G020082F04LogDown_exact : rdn (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK) = q11EdgeS002G020082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogArgument = N3.frac (75138643202064976527598713664759312141136921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101196625050436958202254736620220673600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75138643202064976527598713664759312141136921 : Int) * 1 * (101196625050436958202254736620220673600000000 : Int) = (75138643202064976527598713664759312141136921 : Int) * 1581197266413077471910230259690948025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK) = N3.frac (75138643202064976527598713664759312141136921) (101196625050436958202254736620220673600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101196625050436958202254736620220673600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816389003633 : Int) * 101196625050436958202254736620220673600000000 ≤ (75138643202064976527598713664759312141136921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34022548361282526626452018663428671202717696 rfl
  have hInt18 : (75138643202064976527598713664759312141136921 : Int) * 1099511627776 < ((816389003633 : Int)+1) * 101196625050436958202254736620220673600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67174076689154431575802717956792002397282303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK)) = N3.frac (816389003633) 1099511627776 := root129_rdn_cert (816389003633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F04LogDown = N3.frac (816389003633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816389003633 : Int) * 1099511627776 = (816389003633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK)) = q11EdgeS002G020082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F04LogUp_exact : rup (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK) = q11EdgeS002G020082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogArgument = N3.frac (75138643202064976527598713664759312141136921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101196625050436958202254736620220673600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75138643202064976527598713664759312141136921 : Int) * 1 * (101196625050436958202254736620220673600000000 : Int) = (75138643202064976527598713664759312141136921 : Int) * 1581197266413077471910230259690948025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK) = N3.frac (75138643202064976527598713664759312141136921) (101196625050436958202254736620220673600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101196625050436958202254736620220673600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816389003634 : Int)-1) * 101196625050436958202254736620220673600000000 < (75138643202064976527598713664759312141136921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34022548361282526626452018663428671202717695 rfl
  have hInt18 : (75138643202064976527598713664759312141136921 : Int) * 1099511627776 ≤ (816389003634 : Int) * 101196625050436958202254736620220673600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67174076689154431575802717956792002397282304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK)) = N3.frac (816389003634) 1099511627776 := root129_rup_cert (816389003634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F04LogUp = N3.frac (408194501817) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816389003634 : Int) * 549755813888 = (408194501817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082F04LogArgument / pow2z q11EdgeS002G020082F04LogK)) = q11EdgeS002G020082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F04LogY_exact : logCoordinate q11EdgeS002G020082F04LogDown = q11EdgeS002G020082F04LogY := by
  have hBridge1 : q11EdgeS002G020082F04LogDown = N3.frac (816389003633) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816389003633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283122624143 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082F04LogDown - (1 : Rat)) = N3.frac (-283122624143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816389003633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915900631409 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082F04LogDown + (1 : Rat)) = N3.frac (1915900631409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283122624143 : Int) * 1099511627776 * (1915900631409 : Int) = (-283122624143 : Int) * 1099511627776 * (1915900631409 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082F04LogDown - (1 : Rat)) / (q11EdgeS002G020082F04LogDown + (1 : Rat))) = N3.frac (-283122624143) (1915900631409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082F04LogDown = ((q11EdgeS002G020082F04LogDown - (1 : Rat)) / (q11EdgeS002G020082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082F04LogDown = N3.frac (-283122624143) (1915900631409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt23 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283122624143 : Int) * 1915900631409 = (-283122624143 : Int) * 1915900631409 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082F04LogDown = q11EdgeS002G020082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082F04LogH0 : Rat := ((86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124 : Rat) / 85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795)
def q11EdgeS002G020082F04LogH1 : Rat := ((7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121 : Rat) / 23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195)
def q11EdgeS002G020082F04LogH2 : Rat := ((1289569006050106712322162366652303769169205864052326278772466751813367283744 : Rat) / 6347129482706401417408274020785678111660980232526928740203344488608645923595)
def q11EdgeS002G020082F04LogH3 : Rat := ((50258249683644844490360514677651676293741979960445 : Rat) / 345828987092716808086540115315129690065881497709999)
def q11EdgeS002G020082F04LogH4 : Rat := ((1522179752091926654405116 : Rat) / 13459142507922484550192697)
def q11EdgeS002G020082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F04LogP1 : Rat := ((80158420301618446484449 : Rat) / 3670675229433404877325281)
def q11EdgeS002G020082F04LogP2 : Rat := ((6425372345250916317069660080852425327198833601 : Rat) / 13473856639975979535839225272018039872696681728961)
def q11EdgeS002G020082F04LogP3 : Rat := ((515047697045018780387245048933257973619264166328700741082351785170849 : Rat) / 49458151813296634421363174187940348922033612201508535637948138872275163041)
def q11EdgeS002G020082F04LogP4 : Rat := ((41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201 : Rat) / 181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521)
def q11EdgeS002G020082F04LogP5 : Rat := ((3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249 : Rat) / 666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401)
def q11EdgeS002G020082F04LogP6 : Rat := ((265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801 : Rat) / 2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681)
theorem q11EdgeS002G020082F04LogH6_exact : hsum (q11EdgeS002G020082F04LogY ^ 2) 6 0 = q11EdgeS002G020082F04LogH6 := by
  have hBridge1 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt2 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge6 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge8 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082F04LogH5_exact : hsum (q11EdgeS002G020082F04LogY ^ 2) 5 1 = q11EdgeS002G020082F04LogH5 := by
  have hBridge1 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt2 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge6 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge8 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80158420301618446484449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3670675229433404877325281 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH6)) = q11EdgeS002G020082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 5 0 q11EdgeS002G020082F04LogH6 q11EdgeS002G020082F04LogH5 q11EdgeS002G020082F04LogH6_exact hBridge32
theorem q11EdgeS002G020082F04LogH4_exact : hsum (q11EdgeS002G020082F04LogY ^ 2) 4 2 = q11EdgeS002G020082F04LogH4 := by
  have hBridge1 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt2 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge6 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge8 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogH4 = N3.frac (1522179752091926654405116) (13459142507922484550192697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40377427523767453650578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80158420301618446484449 : Int) * (1 : Int) * (40377427523767453650578091 : Int) = (80158420301618446484449 : Int) * 3670675229433404877325281 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH5) = N3.frac (80158420301618446484449) (40377427523767453650578091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40377427523767453650578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13459142507922484550192697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40377427523767453650578091 + (80158420301618446484449 : Int) * 9) * (13459142507922484550192697 : Int) = (1522179752091926654405116 : Int) * 9 * 40377427523767453650578091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH5)) = N3.frac (1522179752091926654405116) (13459142507922484550192697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13459142507922484550192697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13459142507922484550192697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1522179752091926654405116 : Int) * 13459142507922484550192697 = (1522179752091926654405116 : Int) * 13459142507922484550192697 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH5)) = q11EdgeS002G020082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 4 1 q11EdgeS002G020082F04LogH5 q11EdgeS002G020082F04LogH4 q11EdgeS002G020082F04LogH5_exact hBridge32
theorem q11EdgeS002G020082F04LogH3_exact : hsum (q11EdgeS002G020082F04LogY ^ 2) 3 3 = q11EdgeS002G020082F04LogH3 := by
  have hBridge1 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt2 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge6 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge8 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogH3 = N3.frac (50258249683644844490360514677651676293741979960445) (345828987092716808086540115315129690065881497709999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F04LogH4 = N3.frac (1522179752091926654405116) (13459142507922484550192697) := rfl
  have hInt19 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13459142507922484550192697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49404141013245258298077159330732812866554499672857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80158420301618446484449 : Int) * (1522179752091926654405116 : Int) * (49404141013245258298077159330732812866554499672857 : Int) = (122015524342798027469050763845551918169640041084 : Int) * 3670675229433404877325281 * 13459142507922484550192697 := rfl
  have hBridge23 : ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH4) = N3.frac (122015524342798027469050763845551918169640041084) (49404141013245258298077159330732812866554499672857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49404141013245258298077159330732812866554499672857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345828987092716808086540115315129690065881497709999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49404141013245258298077159330732812866554499672857 + (122015524342798027469050763845551918169640041084 : Int) * 7) * (345828987092716808086540115315129690065881497709999 : Int) = (50258249683644844490360514677651676293741979960445 : Int) * 7 * 49404141013245258298077159330732812866554499672857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH4)) = N3.frac (50258249683644844490360514677651676293741979960445) (345828987092716808086540115315129690065881497709999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345828987092716808086540115315129690065881497709999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345828987092716808086540115315129690065881497709999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50258249683644844490360514677651676293741979960445 : Int) * 345828987092716808086540115315129690065881497709999 = (50258249683644844490360514677651676293741979960445 : Int) * 345828987092716808086540115315129690065881497709999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH4)) = q11EdgeS002G020082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 3 2 q11EdgeS002G020082F04LogH4 q11EdgeS002G020082F04LogH3 q11EdgeS002G020082F04LogH4_exact hBridge32
theorem q11EdgeS002G020082F04LogH2_exact : hsum (q11EdgeS002G020082F04LogY ^ 2) 2 4 = q11EdgeS002G020082F04LogH2 := by
  have hBridge1 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt2 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge6 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge8 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogH2 = N3.frac (1289569006050106712322162366652303769169205864052326278772466751813367283744) (6347129482706401417408274020785678111660980232526928740203344488608645923595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F04LogH3 = N3.frac (50258249683644844490360514677651676293741979960445) (345828987092716808086540115315129690065881497709999) := rfl
  have hInt19 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345828987092716808086540115315129690065881497709999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1269425896541280283481654804157135622332196046505385748040668897721729184719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80158420301618446484449 : Int) * (50258249683644844490360514677651676293741979960445 : Int) * (1269425896541280283481654804157135622332196046505385748040668897721729184719 : Int) = (4028621901765285768101512499033629367401963509388106146359570818327619805 : Int) * 3670675229433404877325281 * 345828987092716808086540115315129690065881497709999 := rfl
  have hBridge23 : ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH3) = N3.frac (4028621901765285768101512499033629367401963509388106146359570818327619805) (1269425896541280283481654804157135622332196046505385748040668897721729184719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1269425896541280283481654804157135622332196046505385748040668897721729184719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6347129482706401417408274020785678111660980232526928740203344488608645923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1269425896541280283481654804157135622332196046505385748040668897721729184719 + (4028621901765285768101512499033629367401963509388106146359570818327619805 : Int) * 5) * (6347129482706401417408274020785678111660980232526928740203344488608645923595 : Int) = (1289569006050106712322162366652303769169205864052326278772466751813367283744 : Int) * 5 * 1269425896541280283481654804157135622332196046505385748040668897721729184719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH3)) = N3.frac (1289569006050106712322162366652303769169205864052326278772466751813367283744) (6347129482706401417408274020785678111660980232526928740203344488608645923595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6347129482706401417408274020785678111660980232526928740203344488608645923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6347129482706401417408274020785678111660980232526928740203344488608645923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1289569006050106712322162366652303769169205864052326278772466751813367283744 : Int) * 6347129482706401417408274020785678111660980232526928740203344488608645923595 = (1289569006050106712322162366652303769169205864052326278772466751813367283744 : Int) * 6347129482706401417408274020785678111660980232526928740203344488608645923595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH3)) = q11EdgeS002G020082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 2 3 q11EdgeS002G020082F04LogH3 q11EdgeS002G020082F04LogH2 q11EdgeS002G020082F04LogH3_exact hBridge32
theorem q11EdgeS002G020082F04LogH1_exact : hsum (q11EdgeS002G020082F04LogY ^ 2) 1 5 = q11EdgeS002G020082F04LogH1 := by
  have hBridge1 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt2 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge6 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge8 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogH1 = N3.frac (7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121) (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F04LogH2 = N3.frac (1289569006050106712322162366652303769169205864052326278772466751813367283744) (6347129482706401417408274020785678111660980232526928740203344488608645923595) := rfl
  have hInt19 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6347129482706401417408274020785678111660980232526928740203344488608645923595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80158420301618446484449 : Int) * (1289569006050106712322162366652303769169205864052326278772466751813367283744 : Int) * (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) = (103369814394904795130467266411057170563757576256269764270683000850491279038268992079340309066497056 : Int) * 3670675229433404877325281 * 6347129482706401417408274020785678111660980232526928740203344488608645923595 := rfl
  have hBridge23 : ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH2) = N3.frac (103369814394904795130467266411057170563757576256269764270683000850491279038268992079340309066497056) (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 + (103369814394904795130467266411057170563757576256269764270683000850491279038268992079340309066497056 : Int) * 3) * (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) = (7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121 : Int) * 3 * 23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH2)) = N3.frac (7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121) (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121 : Int) * 23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 = (7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121 : Int) * 23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH2)) = q11EdgeS002G020082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 1 4 q11EdgeS002G020082F04LogH2 q11EdgeS002G020082F04LogH1 q11EdgeS002G020082F04LogH2_exact hBridge32
theorem q11EdgeS002G020082F04LogH0_exact : hsum (q11EdgeS002G020082F04LogY ^ 2) 0 6 = q11EdgeS002G020082F04LogH0 := by
  have hBridge1 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt2 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge6 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge8 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F04LogH0 = N3.frac (86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124) (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F04LogH1 = N3.frac (7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121) (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195) := rfl
  have hInt19 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80158420301618446484449 : Int) * (7869453471120520940940828261888023631449873987088424086713867433564363494900980763581457418229132121 : Int) * (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) = (630802958882108918843756376512185838841074232376687354194621146358580248403078597093068240471144239628325187068388792886329 : Int) * 3670675229433404877325281 * 23298250970176848437431082986430899382658349232496462967329553298141616647588135314506351327487905195 := rfl
  have hBridge23 : ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH1) = N3.frac (630802958882108918843756376512185838841074232376687354194621146358580248403078597093068240471144239628325187068388792886329) (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 + (630802958882108918843756376512185838841074232376687354194621146358580248403078597093068240471144239628325187068388792886329 : Int) * 1) * (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) = (86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124 : Int) * 1 * 85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH1)) = N3.frac (86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124) (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124 : Int) * 85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 = (86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124 : Int) * 85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F04LogY ^ 2) * q11EdgeS002G020082F04LogH1)) = q11EdgeS002G020082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 0 5 q11EdgeS002G020082F04LogH1 q11EdgeS002G020082F04LogH0 q11EdgeS002G020082F04LogH1_exact hBridge32
theorem q11EdgeS002G020082F04LogP0_exact : (q11EdgeS002G020082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F04LogP0 := by
  have hBridge1 : q11EdgeS002G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082F04LogP1_exact : (q11EdgeS002G020082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F04LogP1 := by
  have hBridge1 : q11EdgeS002G020082F04LogP1 = N3.frac (80158420301618446484449) (3670675229433404877325281) := rfl
  have hBridge2 : q11EdgeS002G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt4 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge8 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge10 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80158420301618446484449 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1 * 3670675229433404877325281 := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogP0 * (q11EdgeS002G020082F04LogY ^ 2)) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80158420301618446484449 : Int) * 3670675229433404877325281 = (80158420301618446484449 : Int) * 3670675229433404877325281 := rfl
  have hBridge19 : (q11EdgeS002G020082F04LogP0 * (q11EdgeS002G020082F04LogY ^ 2)) = q11EdgeS002G020082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 0 q11EdgeS002G020082F04LogP0 q11EdgeS002G020082F04LogP1 q11EdgeS002G020082F04LogP0_exact hBridge19
theorem q11EdgeS002G020082F04LogP2_exact : (q11EdgeS002G020082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F04LogP2 := by
  have hBridge1 : q11EdgeS002G020082F04LogP2 = N3.frac (6425372345250916317069660080852425327198833601) (13473856639975979535839225272018039872696681728961) := rfl
  have hBridge2 : q11EdgeS002G020082F04LogP1 = N3.frac (80158420301618446484449) (3670675229433404877325281) := rfl
  have hBridge3 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt4 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge8 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge10 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge9.trans hBridge8
  have hInt11 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13473856639975979535839225272018039872696681728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80158420301618446484449 : Int) * (80158420301618446484449 : Int) * (13473856639975979535839225272018039872696681728961 : Int) = (6425372345250916317069660080852425327198833601 : Int) * 3670675229433404877325281 * 3670675229433404877325281 := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogP1 * (q11EdgeS002G020082F04LogY ^ 2)) = N3.frac (6425372345250916317069660080852425327198833601) (13473856639975979535839225272018039872696681728961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13473856639975979535839225272018039872696681728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13473856639975979535839225272018039872696681728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6425372345250916317069660080852425327198833601 : Int) * 13473856639975979535839225272018039872696681728961 = (6425372345250916317069660080852425327198833601 : Int) * 13473856639975979535839225272018039872696681728961 := rfl
  have hBridge19 : (q11EdgeS002G020082F04LogP1 * (q11EdgeS002G020082F04LogY ^ 2)) = q11EdgeS002G020082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 1 q11EdgeS002G020082F04LogP1 q11EdgeS002G020082F04LogP2 q11EdgeS002G020082F04LogP1_exact hBridge19
theorem q11EdgeS002G020082F04LogP3_exact : (q11EdgeS002G020082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F04LogP3 := by
  have hBridge1 : q11EdgeS002G020082F04LogP3 = N3.frac (515047697045018780387245048933257973619264166328700741082351785170849) (49458151813296634421363174187940348922033612201508535637948138872275163041) := rfl
  have hBridge2 : q11EdgeS002G020082F04LogP2 = N3.frac (6425372345250916317069660080852425327198833601) (13473856639975979535839225272018039872696681728961) := rfl
  have hBridge3 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt4 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge8 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge10 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge9.trans hBridge8
  have hInt11 : (13473856639975979535839225272018039872696681728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49458151813296634421363174187940348922033612201508535637948138872275163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6425372345250916317069660080852425327198833601 : Int) * (80158420301618446484449 : Int) * (49458151813296634421363174187940348922033612201508535637948138872275163041 : Int) = (515047697045018780387245048933257973619264166328700741082351785170849 : Int) * 13473856639975979535839225272018039872696681728961 * 3670675229433404877325281 := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogP2 * (q11EdgeS002G020082F04LogY ^ 2)) = N3.frac (515047697045018780387245048933257973619264166328700741082351785170849) (49458151813296634421363174187940348922033612201508535637948138872275163041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49458151813296634421363174187940348922033612201508535637948138872275163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49458151813296634421363174187940348922033612201508535637948138872275163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515047697045018780387245048933257973619264166328700741082351785170849 : Int) * 49458151813296634421363174187940348922033612201508535637948138872275163041 = (515047697045018780387245048933257973619264166328700741082351785170849 : Int) * 49458151813296634421363174187940348922033612201508535637948138872275163041 := rfl
  have hBridge19 : (q11EdgeS002G020082F04LogP2 * (q11EdgeS002G020082F04LogY ^ 2)) = q11EdgeS002G020082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 2 q11EdgeS002G020082F04LogP2 q11EdgeS002G020082F04LogP3 q11EdgeS002G020082F04LogP2_exact hBridge19
theorem q11EdgeS002G020082F04LogP4_exact : (q11EdgeS002G020082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F04LogP4 := by
  have hBridge1 : q11EdgeS002G020082F04LogP4 = N3.frac (41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201) (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521) := rfl
  have hBridge2 : q11EdgeS002G020082F04LogP3 = N3.frac (515047697045018780387245048933257973619264166328700741082351785170849) (49458151813296634421363174187940348922033612201508535637948138872275163041) := rfl
  have hBridge3 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt4 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge8 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge10 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge9.trans hBridge8
  have hInt11 : (49458151813296634421363174187940348922033612201508535637948138872275163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515047697045018780387245048933257973619264166328700741082351785170849 : Int) * (80158420301618446484449 : Int) * (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 : Int) = (41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201 : Int) * 49458151813296634421363174187940348922033612201508535637948138872275163041 * 3670675229433404877325281 := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogP3 * (q11EdgeS002G020082F04LogY ^ 2)) = N3.frac (41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201) (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201 : Int) * 181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 = (41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201 : Int) * 181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 := rfl
  have hBridge19 : (q11EdgeS002G020082F04LogP3 * (q11EdgeS002G020082F04LogY ^ 2)) = q11EdgeS002G020082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 3 q11EdgeS002G020082F04LogP3 q11EdgeS002G020082F04LogP4 q11EdgeS002G020082F04LogP3_exact hBridge19
theorem q11EdgeS002G020082F04LogP5_exact : (q11EdgeS002G020082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F04LogP5 := by
  have hBridge1 : q11EdgeS002G020082F04LogP5 = N3.frac (3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249) (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401) := rfl
  have hBridge2 : q11EdgeS002G020082F04LogP4 = N3.frac (41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201) (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521) := rfl
  have hBridge3 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt4 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge8 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge10 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge9.trans hBridge8
  have hInt11 : (181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41285409775115260554280249642291077637985601566345197631417557821554734683741559854886627201 : Int) * (80158420301618446484449 : Int) * (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 : Int) = (3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249 : Int) * 181544812754624793018943503790370644540194929084388023122048467258246363487699755697452088266139521 * 3670675229433404877325281 := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogP4 * (q11EdgeS002G020082F04LogY ^ 2)) = N3.frac (3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249) (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249 : Int) * 666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 = (3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249 : Int) * 666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 := rfl
  have hBridge19 : (q11EdgeS002G020082F04LogP4 * (q11EdgeS002G020082F04LogY ^ 2)) = q11EdgeS002G020082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 4 q11EdgeS002G020082F04LogP4 q11EdgeS002G020082F04LogP5 q11EdgeS002G020082F04LogP4_exact hBridge19
theorem q11EdgeS002G020082F04LogP6_exact : (q11EdgeS002G020082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F04LogP6 := by
  have hBridge1 : q11EdgeS002G020082F04LogP6 = N3.frac (265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801) (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681) := rfl
  have hBridge2 : q11EdgeS002G020082F04LogP5 = N3.frac (3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249) (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401) := rfl
  have hBridge3 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hInt4 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge8 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge10 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge9.trans hBridge8
  have hInt11 : (666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3309373229078235762763578887943538369418661180100594202182864897599878690363011974649941727411987352686921306897249 : Int) * (80158420301618446484449 : Int) * (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 : Int) = (265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801 : Int) * 666392047210526890224847314950943908870667205859264225520904613011245864922891379309302437805466634954027564087142046530401 * 3670675229433404877325281 := rfl
  have hBridge15 : (q11EdgeS002G020082F04LogP5 * (q11EdgeS002G020082F04LogY ^ 2)) = N3.frac (265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801) (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801 : Int) * 2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 = (265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801 : Int) * 2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 := rfl
  have hBridge19 : (q11EdgeS002G020082F04LogP5 * (q11EdgeS002G020082F04LogY ^ 2)) = q11EdgeS002G020082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04LogY ^ 2) 5 q11EdgeS002G020082F04LogP5 q11EdgeS002G020082F04LogP6 q11EdgeS002G020082F04LogP5_exact hBridge19
def q11EdgeS002G020082F04LogPositive : QI := ⟨((1061345561403 : Rat) / 274877906944), ((4245382245687 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082F04LogPositive_exact : logPos q11EdgeS002G020082F04LogArgument q11EdgeS002G020082F04LogK = q11EdgeS002G020082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082F04LogArgument q11EdgeS002G020082F04LogK q11EdgeS002G020082F04LogDown q11EdgeS002G020082F04LogUp q11EdgeS002G020082F04LogY q11EdgeS002G020082F04LogH0 q11EdgeS002G020082F04LogP6 q11EdgeS002G020082F04LogPositive
    q11EdgeS002G020082F04LogDown_exact q11EdgeS002G020082F04LogUp_exact q11EdgeS002G020082F04LogY_exact q11EdgeS002G020082F04LogH0_exact q11EdgeS002G020082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F04LogDown = N3.frac (816389003633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082F04LogUp = N3.frac (408194501817) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G020082F04LogY = N3.frac (-283122624143) (1915900631409) := rfl
  have hBridge7 : q11EdgeS002G020082F04LogH0 = N3.frac (86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124) (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795) := rfl
  have hBridge8 : q11EdgeS002G020082F04LogP6 = N3.frac (265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801) (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816389003633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816389003632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915900631409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915900631408 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283122624143 : Int) * 1 < (0 : Int) * 1915900631409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283122624142 rfl
  have hBridge16 : q11EdgeS002G020082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082F04LogY) = N3.frac (283122624143) (1915900631409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283122624143) (1915900631409))
  have hInt18 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283122624143 : Int) * (86151115684233059831032495128549987477243365650982262962710713149468466246840805608453547758839362392061862578251618097621124 : Int) * (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 : Int) = (-24391329945367228869756244205899936573106930178943367755551134863456448349434991267437520225600776804441500125546849796734362172669196732 : Int) * 1915900631409 * 85520312725350950912188738752037801638402291418605575608516092003109885998437727011360479518368218152433537391183229304734795 := rfl
  have hBridge22 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0) = N3.frac (-24391329945367228869756244205899936573106930178943367755551134863456448349434991267437520225600776804441500125546849796734362172669196732) (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24391329945367228869756244205899936573106930178943367755551134863456448349434991267437520225600776804441500125546849796734362172669196732 : Int) * (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 : Int) = (-48782659890734457739512488411799873146213860357886735511102269726912896698869982534875040451201553608883000251093699593468724345338393464 : Int) * 1 * 163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) = N3.frac (-48782659890734457739512488411799873146213860357886735511102269726912896698869982534875040451201553608883000251093699593468724345338393464) (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4686501357605098631134110726067610802511311947371479637730225031810564751251989271899369986677555477653275775347941063293724695093192437969558833465633045092529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283122624143 : Int) * (265274130231377447322425351843008651516967406122988800377107338242626346906479523482189861302393201171115213617311572319043665260119380801 : Int) * (4686501357605098631134110726067610802511311947371479637730225031810564751251989271899369986677555477653275775347941063293724695093192437969558833465633045092529 : Int) = (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543 : Int) * 1915900631409 * 2446108780787097167458570550769371006719314142562793567670181775013706546073674368216875006643731096477722156399536517155786802168695374203132367681 := rfl
  have hBridge32 : ((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) = N3.frac (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543) (4686501357605098631134110726067610802511311947371479637730225031810564751251989271899369986677555477653275775347941063293724695093192437969558833465633045092529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915900631409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283122624143 : Int) * (-283122624143 : Int) * (3670675229433404877325281 : Int) = (80158420301618446484449 : Int) * 1915900631409 * 1915900631409 := rfl
  have hBridge37 : (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) = N3.frac (80158420301618446484449) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082F04LogY ^ 2) = (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogY) := pow_two q11EdgeS002G020082F04LogY
  have hBridge39 : (q11EdgeS002G020082F04LogY ^ 2) = N3.frac (80158420301618446484449) (3670675229433404877325281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3670675229433404877325281 - (80158420301618446484449 : Int) * 1) * (3670675229433404877325281 : Int) = (3590516809131786430840832 : Int) * 1 * 3670675229433404877325281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2)) = N3.frac (3590516809131786430840832) (3670675229433404877325281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4686501357605098631134110726067610802511311947371479637730225031810564751251989271899369986677555477653275775347941063293724695093192437969558833465633045092529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3670675229433404877325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4584159820398332135212767302688490176963103073956229450548912497449477515353142726074249441781180948913782229006203681255003838784210834108865985871125296447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3590516809131786430840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543 : Int) * 3670675229433404877325281 * (4584159820398332135212767302688490176963103073956229450548912497449477515353142726074249441781180948913782229006203681255003838784210834108865985871125296447488 : Int) = (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543 : Int) * 4686501357605098631134110726067610802511311947371479637730225031810564751251989271899369986677555477653275775347941063293724695093192437969558833465633045092529 * (3590516809131786430840832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))) = N3.frac (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543) (4584159820398332135212767302688490176963103073956229450548912497449477515353142726074249441781180948913782229006203681255003838784210834108865985871125296447488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4584159820398332135212767302688490176963103073956229450548912497449477515353142726074249441781180948913782229006203681255003838784210834108865985871125296447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543 : Int) * (2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 : Int) = (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543 : Int) * 1 * 4584159820398332135212767302688490176963103073956229450548912497449477515353142726074249441781180948913782229006203681255003838784210834108865985871125296447488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2)))) = N3.frac (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543) (2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G020082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G020082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G020082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408194501817 : Int) * 1099511627776 - (816389003633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G020082F04LogUp - q11EdgeS002G020082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816389003633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816389003633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816389003633 : Int) = (1 : Int) * 1099511627776 * (816389003633 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082F04LogUp - q11EdgeS002G020082F04LogDown) / q11EdgeS002G020082F04LogDown) = N3.frac (1) (816389003633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48782659890734457739512488411799873146213860357886735511102269726912896698869982534875040451201553608883000251093699593468724345338393464 : Int) * 2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 - (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543 : Int) * 163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155) * (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 : Int) = (-37533205789525295183433024268111877268758922636737027458625649884782629473344031850228952504570679412843662982415430482748416679979850361546123322344041781703161 : Int) * 163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 * 2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) = N3.frac (-37533205789525295183433024268111877268758922636737027458625649884782629473344031850228952504570679412843662982415430482748416679979850361546123322344041781703161) (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12022437578292287227473363954919193255089314893130904187211522453294814269276754852966485943697211846840764169470844386531124645859317582892781697412104192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37533205789525295183433024268111877268758922636737027458625649884782629473344031850228952504570679412843662982415430482748416679979850361546123322344041781703161 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920) * (12022437578292287227473363954919193255089314893130904187211522453294814269276754852966485943697211846840764169470844386531124645859317582892781697412104192000000000000000000000 : Int) = (46420466827721349753104418595211308525551564251060119330658290474107491999727930535000989349765174713681824687803516135267056622995944882242261439206461656011057224149918140759 : Int) * 126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) + ((q11EdgeS002G020082F04LogK : Rat) * L2.lo)) = N3.frac (46420466827721349753104418595211308525551564251060119330658290474107491999727930535000989349765174713681824687803516135267056622995944882242261439206461656011057224149918140759) (12022437578292287227473363954919193255089314893130904187211522453294814269276754852966485943697211846840764169470844386531124645859317582892781697412104192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48782659890734457739512488411799873146213860357886735511102269726912896698869982534875040451201553608883000251093699593468724345338393464 : Int) * 2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 + (75105107868359510643433814625022670785735629710940594960966217586834269356392332898173782656082770761568240053123259727808962520645885777831413278543 : Int) * 163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155) * (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 : Int) = (-37533205781263733317913478097334157660006428850306108190422184439076345538792262221025795885771563320674558198642924076904858109920864484275075886782586321063431 : Int) * 163848421148795024453780969089208570844451244830858844638683870066295366176016849568632317225350681371605669697675359654553025813792176155 * 2292079910199166067606383651344245088481551536978114725274456248724738757676571363037124720890590474456891114503101840627501919392105417054432992935562648223744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) = N3.frac (-37533205781263733317913478097334157660006428850306108190422184439076345538792262221025795885771563320674558198642924076904858109920864484275075886782586321063431) (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816389003633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18009199294422019102621585831990497123783619219113758555727870525694375953173060709577408521283210870732715899667228747787515080937971133999116373065135093186560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37533205781263733317913478097334157660006428850306108190422184439076345538792262221025795885771563320674558198642924076904858109920864484275075886782586321063431 : Int) * 816389003633 + (1 : Int) * 126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920) * (18009199294422019102621585831990497123783619219113758555727870525694375953173060709577408521283210870732715899667228747787515080937971133999116373065135093186560 : Int) = (-5361886540158473750202434928038984183437524963608862002333604252839710669718706721481456768318238403866673522481153455447296264784982620064329765539280815309313 : Int) * 126064395060954133718351100823933479866485334533796309890095093679860631672211424967041859648982476095129011297670601234512605566565797937993814611455945652305920 * 816389003633 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) + ((q11EdgeS002G020082F04LogUp - q11EdgeS002G020082F04LogDown) / q11EdgeS002G020082F04LogDown)) = N3.frac (-5361886540158473750202434928038984183437524963608862002333604252839710669718706721481456768318238403866673522481153455447296264784982620064329765539280815309313) (18009199294422019102621585831990497123783619219113758555727870525694375953173060709577408521283210870732715899667228747787515080937971133999116373065135093186560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18009199294422019102621585831990497123783619219113758555727870525694375953173060709577408521283210870732715899667228747787515080937971133999116373065135093186560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1717491082613183889639051993559884750727044984732986312458788921899259181325250693280926563385315978120109167067263483790160663694188226127540242487443456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5361886540158473750202434928038984183437524963608862002333604252839710669718706721481456768318238403866673522481153455447296264784982620064329765539280815309313 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 18009199294422019102621585831990497123783619219113758555727870525694375953173060709577408521283210870732715899667228747787515080937971133999116373065135093186560) * (1717491082613183889639051993559884750727044984732986312458788921899259181325250693280926563385315978120109167067263483790160663694188226127540242487443456000000000000000000000 : Int) = (6631495261217708578380646766541721388570157798462115031571154022814679935397022795658518832078251941426352494394082321462985563951450819791024152289009342688157712205763971023 : Int) * 18009199294422019102621585831990497123783619219113758555727870525694375953173060709577408521283210870732715899667228747787515080937971133999116373065135093186560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) + ((q11EdgeS002G020082F04LogUp - q11EdgeS002G020082F04LogDown) / q11EdgeS002G020082F04LogDown)) + ((q11EdgeS002G020082F04LogK : Rat) * L2.hi)) = N3.frac (6631495261217708578380646766541721388570157798462115031571154022814679935397022795658518832078251941426352494394082321462985563951450819791024152289009342688157712205763971023) (1717491082613183889639051993559884750727044984732986312458788921899259181325250693280926563385315978120109167067263483790160663694188226127540242487443456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12022437578292287227473363954919193255089314893130904187211522453294814269276754852966485943697211846840764169470844386531124645859317582892781697412104192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245382245612 : Int) * 12022437578292287227473363954919193255089314893130904187211522453294814269276754852966485943697211846840764169470844386531124645859317582892781697412104192000000000000000000000 ≤ (46420466827721349753104418595211308525551564251060119330658290474107491999727930535000989349765174713681824687803516135267056622995944882242261439206461656011057224149918140759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9106814113079671068246880321667289279488327108833695605265318641143874871913366301044824673204603062465564490451552048524993826131994216561137514967298075760592803079582121984 rfl
  have hInt115 : (46420466827721349753104418595211308525551564251060119330658290474107491999727930535000989349765174713681824687803516135267056622995944882242261439206461656011057224149918140759 : Int) * 1099511627776 < ((4245382245612 : Int)+1) * 12022437578292287227473363954919193255089314893130904187211522453294814269276754852966485943697211846840764169470844386531124645859317582892781697412104192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2915623465212616159226483633251903975600987784297208581946203812150939397363388551921661270492608784375199679019292338006130819727323366331644182444806116239407196920417878015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) + ((q11EdgeS002G020082F04LogK : Rat) * L2.lo))) = N3.frac (4245382245612) 1099511627776 := root129_rdn_cert (4245382245612 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1717491082613183889639051993559884750727044984732986312458788921899259181325250693280926563385315978120109167067263483790160663694188226127540242487443456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245382245687 : Int)-1) * 1717491082613183889639051993559884750727044984732986312458788921899259181325250693280926563385315978120109167067263483790160663694188226127540242487443456000000000000000000000 < (6631495261217708578380646766541721388570157798462115031571154022814679935397022795658518832078251941426352494394082321462985563951450819791024152289009342688157712205763971023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275112265788868032580405598920643663791631563163796811243569482480393060767861963906027418074342014101364665776021928276017321121027734739488883303158889967687229152425934847 rfl
  have hInt119 : (6631495261217708578380646766541721388570157798462115031571154022814679935397022795658518832078251941426352494394082321462985563951450819791024152289009342688157712205763971023 : Int) * 1099511627776 ≤ (4245382245687 : Int) * 1717491082613183889639051993559884750727044984732986312458788921899259181325250693280926563385315978120109167067263483790160663694188226127540242487443456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442378816824315857058646394639241086935413421569189501215219439418866120557388729374899145310973964018744501291241555514143342573160491388051359184284566032312770847574065152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) + ((q11EdgeS002G020082F04LogUp - q11EdgeS002G020082F04LogDown) / q11EdgeS002G020082F04LogDown)) + ((q11EdgeS002G020082F04LogK : Rat) * L2.hi))) = N3.frac (4245382245687) 1099511627776 := root129_rup_cert (4245382245687 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082F04LogPositive.lo = N3.frac (1061345561403) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G020082F04LogPositive.hi = N3.frac (4245382245687) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245382245612 : Int) * 274877906944 = (1061345561403 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) + ((q11EdgeS002G020082F04LogK : Rat) * L2.lo))) = q11EdgeS002G020082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245382245687 : Int) * 1099511627776 = (4245382245687 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082F04LogY * q11EdgeS002G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F04LogY) * q11EdgeS002G020082F04LogP6) / ((1 : Rat) - (q11EdgeS002G020082F04LogY ^ 2))))) + ((q11EdgeS002G020082F04LogUp - q11EdgeS002G020082F04LogDown) / q11EdgeS002G020082F04LogDown)) + ((q11EdgeS002G020082F04LogK : Rat) * L2.hi))) = q11EdgeS002G020082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082F04LogValue : QI := ⟨((1061345561403 : Rat) / 274877906944), ((4245382245687 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082F04LogValue_exact : logI q11EdgeS002G020082F04LogArgument = q11EdgeS002G020082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082F04LogArgument q11EdgeS002G020082F04LogK q11EdgeS002G020082F04LogPositive q11EdgeS002G020082F04LogValue q11EdgeS002G020082F04LogK_exact q11EdgeS002G020082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F04LogArgument = N3.frac (75138643202064976527598713664759312141136921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (75138643202064976527598713664759312141136921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75138643202064976527598713664759312141136920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F04LogPositive.lo = N3.frac (1061345561403) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G020082F04LogPositive.hi = N3.frac (4245382245687) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G020082F04LogValue.lo = N3.frac (1061345561403) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G020082F04LogValue.hi = N3.frac (4245382245687) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061345561403 : Int) * 274877906944 = (1061345561403 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G020082F04LogPositive.lo = q11EdgeS002G020082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4245382245687 : Int) * 1099511627776 = (4245382245687 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G020082F04LogPositive.hi = q11EdgeS002G020082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082F04AtanMagnitude : Rat := ((8665435004980249350661 : Rat) / 221086807675000000000)
def q11EdgeS002G020082F04AtanReduced : Rat := ((221086807675000000000 : Rat) / 8665435004980249350661)
def q11EdgeS002G020082F04AtanRatio : Rat := ((221086807675000000000 : Rat) / 8665435004980249350661)
def q11EdgeS002G020082F04AtanDown : Rat := ((7013136549 : Rat) / 274877906944)
def q11EdgeS002G020082F04AtanUp : Rat := ((28052546197 : Rat) / 1099511627776)
def q11EdgeS002G020082F04AtanIndex : Nat := 0
theorem q11EdgeS002G020082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082F04AtanArgument = q11EdgeS002G020082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082F04AtanArgument = N3.frac (8665435004980249350661) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (8665435004980249350661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8665435004980249350661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082F04AtanMagnitude = N3.frac (8665435004980249350661) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8665435004980249350661 : Int) * 221086807675000000000 = (8665435004980249350661 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082F04AtanArgument = q11EdgeS002G020082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082F04AtanMagnitude = q11EdgeS002G020082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G020082F04AtanMagnitude = N3.frac (8665435004980249350661) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (8665435004980249350661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8444348197305249350660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (8665435004980249350661 : Int) = (221086807675000000000 : Int) * 1 * (8665435004980249350661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082F04AtanMagnitude) = N3.frac (221086807675000000000) (8665435004980249350661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082F04AtanReduced = N3.frac (221086807675000000000) (8665435004980249350661) := rfl
  have hInt14 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 8665435004980249350661 = (221086807675000000000 : Int) * 8665435004980249350661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082F04AtanMagnitude) = q11EdgeS002G020082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082F04AtanIndex_exact : atIdx q11EdgeS002G020082F04AtanReduced = q11EdgeS002G020082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G020082F04AtanReduced = N3.frac (221086807675000000000) (8665435004980249350661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8665435004980249350661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8665435004980249350660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 8665435004980249350661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6896740543580249350660 rfl
  have hBridge13 : q11EdgeS002G020082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082F04AtanIndex]
theorem q11EdgeS002G020082F04AtanRatio_exact : (q11EdgeS002G020082F04AtanReduced - (q11EdgeS002G020082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082F04AtanReduced * ((q11EdgeS002G020082F04AtanIndex : Rat) / 4)) = q11EdgeS002G020082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G020082F04AtanReduced = N3.frac (221086807675000000000) (8665435004980249350661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 8665435004980249350661) * (8665435004980249350661 : Int) = (221086807675000000000 : Int) * 8665435004980249350661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082F04AtanReduced - ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (8665435004980249350661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8665435004980249350661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082F04AtanReduced * ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082F04AtanReduced * ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (8665435004980249350661 : Int) = (221086807675000000000 : Int) * 8665435004980249350661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F04AtanReduced - ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F04AtanReduced * ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (8665435004980249350661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082F04AtanRatio = N3.frac (221086807675000000000) (8665435004980249350661) := rfl
  have hInt35 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8665435004980249350661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 8665435004980249350661 = (221086807675000000000 : Int) * 8665435004980249350661 := rfl
  have hBridge38 : ((q11EdgeS002G020082F04AtanReduced - ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F04AtanReduced * ((q11EdgeS002G020082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082F04AtanDown_exact : rdn q11EdgeS002G020082F04AtanRatio = q11EdgeS002G020082F04AtanDown := by
  have hBridge1 : q11EdgeS002G020082F04AtanRatio = N3.frac (221086807675000000000) (8665435004980249350661) := rfl
  have hInt2 : 0 < (8665435004980249350661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28052546196 : Int) * 8665435004980249350661 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 894765003783294364444 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((28052546196 : Int)+1) * 8665435004980249350661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7770670001196954986216 rfl
  have hBridge5 : (rdn q11EdgeS002G020082F04AtanRatio) = N3.frac (28052546196) 1099511627776 := root129_rdn_cert (28052546196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28052546196 : Int) * 274877906944 = (7013136549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082F04AtanRatio) = q11EdgeS002G020082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082F04AtanUp_exact : rup q11EdgeS002G020082F04AtanRatio = q11EdgeS002G020082F04AtanUp := by
  have hBridge1 : q11EdgeS002G020082F04AtanRatio = N3.frac (221086807675000000000) (8665435004980249350661) := rfl
  have hInt2 : 0 < (8665435004980249350661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28052546197 : Int)-1) * 8665435004980249350661 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894765003783294364443 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (28052546197 : Int) * 8665435004980249350661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7770670001196954986217 rfl
  have hBridge5 : (rup q11EdgeS002G020082F04AtanRatio) = N3.frac (28052546197) 1099511627776 := root129_rup_cert (28052546197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F04AtanUp = N3.frac (28052546197) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28052546197 : Int) * 1099511627776 = (28052546197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082F04AtanRatio) = q11EdgeS002G020082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082F04AtanH0 : Rat := ((947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G020082F04AtanH1 : Rat := ((12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G020082F04AtanH2 : Rat := ((33199218577121148195639276478244404507563407952886760304726288447272837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G020082F04AtanH3 : Rat := ((62767120877709851938762476392163461721793455255 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G020082F04AtanH4 : Rat := ((830693844226763280945887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G020082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F04AtanP1 : Rat := ((49184084254919629401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G020082F04AtanP2 : Rat := ((2419074143995032996399324821943183618801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G020082F04AtanP3 : Rat := ((118979946517149282758431210612621037350909044066844975968201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G020082F04AtanP4 : Rat := ((5851919714145301636032928222765087778755380914493317216977278458016550080677601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G020082F04AtanP5 : Rat := ((287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G020082F04AtanP6 : Rat := ((14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G020082F04AtanH6_exact : hsum (-q11EdgeS002G020082F04AtanDown ^ 2) 6 0 = q11EdgeS002G020082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge8 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (-49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082F04AtanH5_exact : hsum (-q11EdgeS002G020082F04AtanDown ^ 2) 5 1 = q11EdgeS002G020082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge8 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (-49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-49184084254919629401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH6)) = q11EdgeS002G020082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F04AtanDown ^ 2) 5 0 q11EdgeS002G020082F04AtanH6 q11EdgeS002G020082F04AtanH5 q11EdgeS002G020082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e1430c42ef5e7646 : q11EdgeS002G020082F04AtanH4 = N3.frac (830693844226763280945887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanH4_exact : hsum (-q11EdgeS002G020082F04AtanDown ^ 2) 4 2 = q11EdgeS002G020082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge8 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (-49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F04AtanH4 = N3.frac (830693844226763280945887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1430c42ef5e7646
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49184084254919629401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-49184084254919629401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH5) = N3.frac (-49184084254919629401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-49184084254919629401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830693844226763280945887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH5)) = N3.frac (830693844226763280945887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830693844226763280945887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830693844226763280945887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH5)) = q11EdgeS002G020082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F04AtanDown ^ 2) 4 1 q11EdgeS002G020082F04AtanH5 q11EdgeS002G020082F04AtanH4 q11EdgeS002G020082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13539bfa67be8485 : q11EdgeS002G020082F04AtanH3 = N3.frac (62767120877709851938762476392163461721793455255) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanH3_exact : hsum (-q11EdgeS002G020082F04AtanDown ^ 2) 3 3 = q11EdgeS002G020082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge8 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (-49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F04AtanH3 = N3.frac (62767120877709851938762476392163461721793455255) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13539bfa67be8485
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F04AtanH4 = N3.frac (830693844226763280945887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1430c42ef5e7646
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49184084254919629401 : Int) * (830693844226763280945887 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4539657336054689686015180516332039863913743 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH4) = N3.frac (-4539657336054689686015180516332039863913743) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4539657336054689686015180516332039863913743 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62767120877709851938762476392163461721793455255 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH4)) = N3.frac (62767120877709851938762476392163461721793455255) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62767120877709851938762476392163461721793455255 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62767120877709851938762476392163461721793455255 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH4)) = q11EdgeS002G020082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F04AtanDown ^ 2) 3 2 q11EdgeS002G020082F04AtanH4 q11EdgeS002G020082F04AtanH3 q11EdgeS002G020082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dc428f39bbea0128 : q11EdgeS002G020082F04AtanH2 = N3.frac (33199218577121148195639276478244404507563407952886760304726288447272837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanH2_exact : hsum (-q11EdgeS002G020082F04AtanDown ^ 2) 2 4 = q11EdgeS002G020082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge8 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (-49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F04AtanH2 = N3.frac (33199218577121148195639276478244404507563407952886760304726288447272837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc428f39bbea0128
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F04AtanH3 = N3.frac (62767120877709851938762476392163461721793455255) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13539bfa67be8485
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-49184084254919629401 : Int) * (62767120877709851938762476392163461721793455255 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-3087143361688006278097221792756096471510795136644998398671875952255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH3) = N3.frac (-3087143361688006278097221792756096471510795136644998398671875952255) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-3087143361688006278097221792756096471510795136644998398671875952255 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33199218577121148195639276478244404507563407952886760304726288447272837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH3)) = N3.frac (33199218577121148195639276478244404507563407952886760304726288447272837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33199218577121148195639276478244404507563407952886760304726288447272837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33199218577121148195639276478244404507563407952886760304726288447272837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH3)) = q11EdgeS002G020082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F04AtanDown ^ 2) 2 3 q11EdgeS002G020082F04AtanH3 q11EdgeS002G020082F04AtanH2 q11EdgeS002G020082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4b5417f974fd04da : q11EdgeS002G020082F04AtanH1 = N3.frac (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanH1_exact : hsum (-q11EdgeS002G020082F04AtanDown ^ 2) 1 5 = q11EdgeS002G020082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge8 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (-49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F04AtanH1 = N3.frac (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4b5417f974fd04da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F04AtanH2 = N3.frac (33199218577121148195639276478244404507563407952886760304726288447272837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc428f39bbea0128
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-49184084254919629401 : Int) * (33199218577121148195639276478244404507563407952886760304726288447272837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1632873163694619527113288243517161167943817328251048318173992372999240065647327337173880637 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH2) = N3.frac (-1632873163694619527113288243517161167943817328251048318173992372999240065647327337173880637) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1632873163694619527113288243517161167943817328251048318173992372999240065647327337173880637 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH2)) = N3.frac (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH2)) = q11EdgeS002G020082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F04AtanDown ^ 2) 1 4 q11EdgeS002G020082F04AtanH2 q11EdgeS002G020082F04AtanH1 q11EdgeS002G020082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9626d2c40cd3a76e : q11EdgeS002G020082F04AtanH0 = N3.frac (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanH0_exact : hsum (-q11EdgeS002G020082F04AtanDown ^ 2) 0 6 = q11EdgeS002G020082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge8 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (-49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F04AtanH0 = N3.frac (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9626d2c40cd3a76e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F04AtanH1 = N3.frac (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4b5417f974fd04da
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-49184084254919629401 : Int) * (12543242994729350432832285575871217988573213852997414158964103190903991086345212128078206194249 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-205642640094232928218984966770234513507061582548452265979633304913509740337873709402715373089230000766272565838283 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH1) = N3.frac (-205642640094232928218984966770234513507061582548452265979633304913509740337873709402715373089230000766272565838283) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-205642640094232928218984966770234513507061582548452265979633304913509740337873709402715373089230000766272565838283 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH1)) = N3.frac (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F04AtanDown ^ 2)) * q11EdgeS002G020082F04AtanH1)) = q11EdgeS002G020082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F04AtanDown ^ 2) 0 5 q11EdgeS002G020082F04AtanH1 q11EdgeS002G020082F04AtanH0 q11EdgeS002G020082F04AtanH1_exact hBridge33
theorem q11EdgeS002G020082F04AtanP0_exact : (q11EdgeS002G020082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f26e799c4345969 : q11EdgeS002G020082F04AtanP1 = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanP1_exact : (q11EdgeS002G020082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G020082F04AtanP1 = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9f26e799c4345969
  have hBridge2 : q11EdgeS002G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge10 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (49184084254919629401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04AtanP0 * (q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49184084254919629401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (49184084254919629401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F04AtanP0 * (q11EdgeS002G020082F04AtanDown ^ 2)) = q11EdgeS002G020082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04AtanDown ^ 2) 0 q11EdgeS002G020082F04AtanP0 q11EdgeS002G020082F04AtanP1 q11EdgeS002G020082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_062cf29bec98be03 : q11EdgeS002G020082F04AtanP2 = N3.frac (2419074143995032996399324821943183618801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanP2_exact : (q11EdgeS002G020082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G020082F04AtanP2 = N3.frac (2419074143995032996399324821943183618801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_062cf29bec98be03
  have hBridge2 : q11EdgeS002G020082F04AtanP1 = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9f26e799c4345969
  have hBridge3 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge10 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49184084254919629401 : Int) * (49184084254919629401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2419074143995032996399324821943183618801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04AtanP1 * (q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (2419074143995032996399324821943183618801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2419074143995032996399324821943183618801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2419074143995032996399324821943183618801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F04AtanP1 * (q11EdgeS002G020082F04AtanDown ^ 2)) = q11EdgeS002G020082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04AtanDown ^ 2) 1 q11EdgeS002G020082F04AtanP1 q11EdgeS002G020082F04AtanP2 q11EdgeS002G020082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c17052fe29e9a4c : q11EdgeS002G020082F04AtanP3 = N3.frac (118979946517149282758431210612621037350909044066844975968201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanP3_exact : (q11EdgeS002G020082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G020082F04AtanP3 = N3.frac (118979946517149282758431210612621037350909044066844975968201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7c17052fe29e9a4c
  have hBridge2 : q11EdgeS002G020082F04AtanP2 = N3.frac (2419074143995032996399324821943183618801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_062cf29bec98be03
  have hBridge3 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge10 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2419074143995032996399324821943183618801 : Int) * (49184084254919629401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (118979946517149282758431210612621037350909044066844975968201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04AtanP2 * (q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (118979946517149282758431210612621037350909044066844975968201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118979946517149282758431210612621037350909044066844975968201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (118979946517149282758431210612621037350909044066844975968201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F04AtanP2 * (q11EdgeS002G020082F04AtanDown ^ 2)) = q11EdgeS002G020082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04AtanDown ^ 2) 2 q11EdgeS002G020082F04AtanP2 q11EdgeS002G020082F04AtanP3 q11EdgeS002G020082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_44c27fa08decf8df : q11EdgeS002G020082F04AtanP4 = N3.frac (5851919714145301636032928222765087778755380914493317216977278458016550080677601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanP4_exact : (q11EdgeS002G020082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G020082F04AtanP4 = N3.frac (5851919714145301636032928222765087778755380914493317216977278458016550080677601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_44c27fa08decf8df
  have hBridge2 : q11EdgeS002G020082F04AtanP3 = N3.frac (118979946517149282758431210612621037350909044066844975968201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7c17052fe29e9a4c
  have hBridge3 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge10 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118979946517149282758431210612621037350909044066844975968201 : Int) * (49184084254919629401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5851919714145301636032928222765087778755380914493317216977278458016550080677601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04AtanP3 * (q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (5851919714145301636032928222765087778755380914493317216977278458016550080677601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5851919714145301636032928222765087778755380914493317216977278458016550080677601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5851919714145301636032928222765087778755380914493317216977278458016550080677601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F04AtanP3 * (q11EdgeS002G020082F04AtanDown ^ 2)) = q11EdgeS002G020082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04AtanDown ^ 2) 3 q11EdgeS002G020082F04AtanP3 q11EdgeS002G020082F04AtanP4 q11EdgeS002G020082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1db60f31e91e268 : q11EdgeS002G020082F04AtanP5 = N3.frac (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanP5_exact : (q11EdgeS002G020082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G020082F04AtanP5 = N3.frac (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d1db60f31e91e268
  have hBridge2 : q11EdgeS002G020082F04AtanP4 = N3.frac (5851919714145301636032928222765087778755380914493317216977278458016550080677601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_44c27fa08decf8df
  have hBridge3 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge10 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5851919714145301636032928222765087778755380914493317216977278458016550080677601 : Int) * (49184084254919629401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04AtanP4 * (q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F04AtanP4 * (q11EdgeS002G020082F04AtanDown ^ 2)) = q11EdgeS002G020082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04AtanDown ^ 2) 4 q11EdgeS002G020082F04AtanP4 q11EdgeS002G020082F04AtanP5 q11EdgeS002G020082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5451b9b31982a9af : q11EdgeS002G020082F04AtanP6 = N3.frac (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanP6_exact : (q11EdgeS002G020082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G020082F04AtanP6 = N3.frac (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5451b9b31982a9af
  have hBridge2 : q11EdgeS002G020082F04AtanP5 = N3.frac (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d1db60f31e91e268
  have hBridge3 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7013136549 : Int) * (7013136549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49184084254919629401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F04AtanDown ^ 2) = (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanDown) := pow_two q11EdgeS002G020082F04AtanDown
  have hBridge10 : (q11EdgeS002G020082F04AtanDown ^ 2) = N3.frac (49184084254919629401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287821312273547708686307118997321839957787818391992115195681584413457002513413588593374697881747001 : Int) * (49184084254919629401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F04AtanP5 * (q11EdgeS002G020082F04AtanDown ^ 2)) = N3.frac (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F04AtanP5 * (q11EdgeS002G020082F04AtanDown ^ 2)) = q11EdgeS002G020082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F04AtanDown ^ 2) 5 q11EdgeS002G020082F04AtanP5 q11EdgeS002G020082F04AtanP6 q11EdgeS002G020082F04AtanP5_exact hBridge19
def q11EdgeS002G020082F04AtanSeries : QI := ⟨((6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Rat) / (5005 * 2 ^ 494)), ((6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G020082F04AtanShifted : QI := ⟨((6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Rat) / (5005 * 2 ^ 494)), ((6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G020082F04AtanPositive : QI := ⟨((7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G020082F04AtanValue : QI := ⟨((849531182251 : Rat) / 549755813888), ((212382795563 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_b42b1749a09fffd3 : q11EdgeS002G020082F04AtanSeries.lo = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfa1ab83676e8542 : q11EdgeS002G020082F04AtanSeries.hi = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanSeries_exact : atser q11EdgeS002G020082F04AtanRatio = q11EdgeS002G020082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082F04AtanRatio q11EdgeS002G020082F04AtanDown q11EdgeS002G020082F04AtanUp q11EdgeS002G020082F04AtanH0 q11EdgeS002G020082F04AtanP6 q11EdgeS002G020082F04AtanSeries
    q11EdgeS002G020082F04AtanDown_exact q11EdgeS002G020082F04AtanUp_exact q11EdgeS002G020082F04AtanH0_exact q11EdgeS002G020082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F04AtanDown = N3.frac (7013136549) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G020082F04AtanUp = N3.frac (28052546197) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082F04AtanH0 = N3.frac (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9626d2c40cd3a76e
  have hBridge7 : q11EdgeS002G020082F04AtanP6 = N3.frac (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5451b9b31982a9af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7013136549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7013136549 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7013136549 : Int) * (947905131460647923117245417442935472671224164613026358181526176734749170386313756627753066385079052606143213450919477 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6647788122431319704834495849271812885239152849419607594063226406658702885183685455987586017612021212086436672180951801804664873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanH0) = N3.frac (6647788122431319704834495849271812885239152849419607594063226406658702885183685455987586017612021212086436672180951801804664873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7013136549 : Int) * (14156227673223703740517133624368392489583682667531189269401001236841810036286902106085700519751025431877369217363176401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (99279557691050385355768721981774810409076426709680799062672769111289503296798689410174701641334212836527687744257217824587380149 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanP6) = N3.frac (99279557691050385355768721981774810409076426709680799062672769111289503296798689410174701641334212836527687744257217824587380149) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (99279557691050385355768721981774810409076426709680799062672769111289503296798689410174701641334212836527687744257217824587380149 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (99279557691050385355768721981774810409076426709680799062672769111289503296798689410174701641334212836527687744257217824587380149 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanP6) / (13 : Rat)) = N3.frac (99279557691050385355768721981774810409076426709680799062672769111289503296798689410174701641334212836527687744257217824587380149) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6647788122431319704834495849271812885239152849419607594063226406658702885183685455987586017612021212086436672180951801804664873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (99279557691050385355768721981774810409076426709680799062672769111289503296798689410174701641334212836527687744257217824587380149 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanH0) - ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanP6) / (13 : Rat))) = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6647788122431319704834495849271812885239152849419607594063226406658702885183685455987586017612021212086436672180951801804664873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (99279557691050385355768721981774810409076426709680799062672769111289503296798689410174701641334212836527687744257217824587380149 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6529804697434427477880829645597846603628522686054375413603538245960366433771079259638009722884860251648710304030192971326444098377827836911854079083829 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanH0) + ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanP6) / (13 : Rat))) = N3.frac (6529804697434427477880829645597846603628522686054375413603538245960366433771079259638009722884860251648710304030192971326444098377827836911854079083829) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28052546197 : Int) * 274877906944 - (7013136549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G020082F04AtanUp - q11EdgeS002G020082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6529804697434427477880829645597846603628522686054375413603538245960366433771079259638009722884860251648710304030192971326444098377827836911854079083829 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanH0) + ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F04AtanUp - q11EdgeS002G020082F04AtanDown)) = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082F04AtanSeries.lo = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b42b1749a09fffd3
  have hBridge52 : q11EdgeS002G020082F04AtanSeries.hi = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfa1ab83676e8542
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanH0) - ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanP6) / (13 : Rat))) = q11EdgeS002G020082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanH0) + ((q11EdgeS002G020082F04AtanDown * q11EdgeS002G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F04AtanUp - q11EdgeS002G020082F04AtanDown)) = q11EdgeS002G020082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58b146369ad9ed80 : q11EdgeS002G020082F04AtanShifted.lo = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2112363f37aa14fa : q11EdgeS002G020082F04AtanShifted.hi = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanShifted_exact : atanS q11EdgeS002G020082F04AtanReduced = q11EdgeS002G020082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082F04AtanReduced q11EdgeS002G020082F04AtanRatio q11EdgeS002G020082F04AtanIndex q11EdgeS002G020082F04AtanSeries q11EdgeS002G020082F04AtanShifted
    q11EdgeS002G020082F04AtanIndex_exact q11EdgeS002G020082F04AtanRatio_exact q11EdgeS002G020082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F04AtanSeries.lo = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b42b1749a09fffd3
  have hBridge5 : q11EdgeS002G020082F04AtanSeries.hi = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfa1ab83676e8542
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082F04AtanSeries.lo) = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082F04AtanSeries.hi) = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082F04AtanShifted.lo = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58b146369ad9ed80
  have hBridge17 : q11EdgeS002G020082F04AtanShifted.hi = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2112363f37aa14fa
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082F04AtanSeries.lo) = q11EdgeS002G020082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082F04AtanSeries.hi) = q11EdgeS002G020082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_667cb80b0ba4efbd : q11EdgeS002G020082F04AtanPositive.lo = N3.frac (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c988f2642078d1e5 : q11EdgeS002G020082F04AtanPositive.hi = N3.frac (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F04AtanPositive_exact : atanP q11EdgeS002G020082F04AtanMagnitude = q11EdgeS002G020082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082F04AtanMagnitude q11EdgeS002G020082F04AtanReduced q11EdgeS002G020082F04AtanShifted q11EdgeS002G020082F04AtanPositive
    q11EdgeS002G020082F04AtanReduced_exact q11EdgeS002G020082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F04AtanMagnitude = N3.frac (8665435004980249350661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (8665435004980249350661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8444348197305249350660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082F04AtanShifted.lo = N3.frac (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58b146369ad9ed80
  have hBridge24 : q11EdgeS002G020082F04AtanShifted.hi = N3.frac (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2112363f37aa14fa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6529804697667248458047198444778606005771208298498533814258899967029733374372621636406493345684705769013343049350616422247363280493497640505531925693749 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F04AtanShifted.hi) = N3.frac (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6529804697434427477804384386175737806904580770128408809588549397393912218492821227422316805346325260802875783766365627442317778814749779186921796369099 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F04AtanShifted.lo) = N3.frac (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082F04AtanPositive.lo = N3.frac (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_667cb80b0ba4efbd
  have hBridge46 : q11EdgeS002G020082F04AtanPositive.hi = N3.frac (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c988f2642078d1e5
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F04AtanShifted.hi) = q11EdgeS002G020082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F04AtanShifted.lo) = q11EdgeS002G020082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082F04AtanValue_exact : atanI q11EdgeS002G020082F04AtanArgument = q11EdgeS002G020082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082F04AtanArgument q11EdgeS002G020082F04AtanMagnitude q11EdgeS002G020082F04AtanPositive q11EdgeS002G020082F04AtanValue
    q11EdgeS002G020082F04AtanMagnitude_exact q11EdgeS002G020082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F04AtanArgument = N3.frac (8665435004980249350661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (8665435004980249350661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8665435004980249350661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F04AtanPositive.lo = N3.frac (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_667cb80b0ba4efbd
  have hBridge10 : q11EdgeS002G020082F04AtanPositive.hi = N3.frac (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c988f2642078d1e5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699062364502 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2686809875447264661208710673871594023485149902517629961672095009292265528128104573265426495057211158479895702398849881206664415157342201740663100205709442032894738432 rfl
  have hInt13 : (7545039464326323210792226922990928342275159629165600078035218744997085634808023322407269454991965922776695180719182752400233047042723043532499052769162589226658119007 : Int) * 1099511627776 < ((1699062364502 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2195799966531341938186568743351780151599766879994301478968555172871792457119685091953989769265531752662271107058225164915747184303544631996206378194290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G020082F04AtanPositive.lo) = N3.frac (1699062364502) 1099511627776 := root129_rdn_cert (1699062364502 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699062364504 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2686809903892869423829733139890874438572981005163739271986432456287129426231124495490404873837799061813296783447126454539492238106129340727794622838469607343075098623 rfl
  have hInt17 : (7545039464330763918600201946890359724402129990034411288751920462272144932588157580874703219579810334287348598740935527830979081241046547831840704602767873309893247649 : Int) * 1099511627776 ≤ (1699062364504 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2195799938085737175565546277332499736511935777348192168654217725876928559016665169729011390484943849328870026009948591582919361354757493009074855561530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G020082F04AtanPositive.hi) = N3.frac (1699062364504) 1099511627776 := root129_rup_cert (1699062364504 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082F04AtanValue.lo = N3.frac (849531182251) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G020082F04AtanValue.hi = N3.frac (212382795563) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699062364502 : Int) * 549755813888 = (849531182251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082F04AtanPositive.lo) = q11EdgeS002G020082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699062364504 : Int) * 137438953472 = (212382795563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082F04AtanPositive.hi) = q11EdgeS002G020082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082F04 : EV := ⟨⟨((3674852556767 : Rat) / 549755813888), ((3674852556897 : Rat) / 549755813888)⟩, ⟨((1061345561403 : Rat) / 549755813888), ((4245382245687 : Rat) / 2199023255552)⟩, ⟨((849531182251 : Rat) / 549755813888), ((212382795563 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G020082F04AtU_exact : edge q11EdgeS002G020082F04U q11EdgeS002G020082Y = q11EdgeS002G020082F04 := by
  refine q11Edge082_exact q11EdgeS002G020082F04U q11EdgeS002G020082Y q11EdgeS002G020082F04LogArgument q11EdgeS002G020082F04AtanArgument q11EdgeS002G020082F04LogValue q11EdgeS002G020082F04AtanValue q11EdgeS002G020082F04
    q11EdgeS002G020082F04LogArgument_exact q11EdgeS002G020082F04AtanArgument_exact q11EdgeS002G020082F04LogValue_exact q11EdgeS002G020082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F04U = N3.frac (8665435004980249350661) (1257456665819175445000) := rfl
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
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (8665435004980249350661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8665435004980249350661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082F04LogValue.lo = N3.frac (1061345561403) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G020082F04LogValue.hi = N3.frac (4245382245687) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061345561403 : Int) * (549755813888 : Int) = (1061345561403 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.lo) = N3.frac (1061345561403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4245382245687 : Int) * (2199023255552 : Int) = (4245382245687 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.hi) = N3.frac (4245382245687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082F04AtanValue.lo = N3.frac (849531182251) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G020082F04AtanValue.hi = N3.frac (212382795563) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061345561403 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511589747515 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.lo) - (1 : Rat)) = N3.frac (511589747515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138258822549262325400607916032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8665435004980249350661 : Int) * (511589747515 : Int) * (138258822549262325400607916032000 : Int) = (886629541261097706573280737671483 : Int) * 1257456665819175445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.lo) - (1 : Rat))) = N3.frac (886629541261097706573280737671483) (138258822549262325400607916032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (849531182251 : Int) * (2160294102332223834384498688 : Int) = (586937928450756908051328125 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.lo) = N3.frac (586937928450756908051328125) (2160294102332223834384498688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138258822549262325400607916032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138258822549262325400607916032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((886629541261097706573280737671483 : Int) * 2160294102332223834384498688 + (586937928450756908051328125 : Int) * 138258822549262325400607916032000) * (138258822549262325400607916032000 : Int) = (924193568681946148688565737671483 : Int) * 138258822549262325400607916032000 * 2160294102332223834384498688 := rfl
  have hBridge57 : ((q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.lo)) = N3.frac (924193568681946148688565737671483) (138258822549262325400607916032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4245382245687 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046358990135 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.hi) - (1 : Rat)) = N3.frac (2046358990135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (553035290197049301602431664128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8665435004980249350661 : Int) * (2046358990135 : Int) * (553035290197049301602431664128000 : Int) = (3546518165174372351367826690945847 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.hi) - (1 : Rat))) = N3.frac (3546518165174372351367826690945847) (553035290197049301602431664128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540073525583055958596124672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (212382795563 : Int) * (540073525583055958596124672 : Int) = (146734482112861951081328125 : Int) * 251491333163835089 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.hi) = N3.frac (146734482112861951081328125) (540073525583055958596124672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (553035290197049301602431664128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540073525583055958596124672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (553035290197049301602431664128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3546518165174372351367826690945847 : Int) * 540073525583055958596124672 + (146734482112861951081328125 : Int) * 553035290197049301602431664128000) * (553035290197049301602431664128000 : Int) = (3696774274857942989275106690945847 : Int) * 553035290197049301602431664128000 * 540073525583055958596124672 := rfl
  have hBridge77 : ((q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.hi)) = N3.frac (3696774274857942989275106690945847) (553035290197049301602431664128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138258822549262325400607916032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7349705113534 : Int) * 138258822549262325400607916032000 ≤ (924193568681946148688565737671483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93846151715186373364778488823808 rfl
  have hInt80 : (924193568681946148688565737671483 : Int) * 1099511627776 < ((7349705113534 : Int)+1) * 138258822549262325400607916032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44412670834075952035829427208191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.lo))) = N3.frac (7349705113534) 1099511627776 := root129_rdn_cert (7349705113534 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (553035290197049301602431664128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7349705113794 : Int)-1) * 553035290197049301602431664128000 < (3696774274857942989275106690945847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249912674148676792548599919542271 rfl
  have hInt84 : (3696774274857942989275106690945847 : Int) * 1099511627776 ≤ (7349705113794 : Int) * 553035290197049301602431664128000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303122616048372509053831744585728 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.hi))) = N3.frac (7349705113794) 1099511627776 := root129_rup_cert (7349705113794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082F04.g.lo = N3.frac (3674852556767) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7349705113534 : Int) * 549755813888 = (3674852556767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.lo))) = q11EdgeS002G020082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082F04.g.hi = N3.frac (3674852556897) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7349705113794 : Int) * 549755813888 = (3674852556897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F04AtanValue.hi))) = q11EdgeS002G020082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082F04.l.lo = N3.frac (1061345561403) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061345561403 : Int) * 549755813888 = (1061345561403 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.lo) = q11EdgeS002G020082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082F04.l.hi = N3.frac (4245382245687) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4245382245687 : Int) * 2199023255552 = (4245382245687 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F04LogValue.hi) = q11EdgeS002G020082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082F04.a.lo = N3.frac (849531182251) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849531182251 : Int) * 549755813888 = (849531182251 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G020082F04AtanValue.lo = q11EdgeS002G020082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082F04.a.hi = N3.frac (212382795563) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212382795563 : Int) * 137438953472 = (212382795563 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G020082F04AtanValue.hi = q11EdgeS002G020082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082F04_exact : edge (q11EdgeS002G020082X + frequencyEdge 4) q11EdgeS002G020082Y = q11EdgeS002G020082F04 := by
  rw [q11EdgeS002G020082F04U_exact]
  exact q11EdgeS002G020082F04AtU_exact

end Li2Lean.P0.Q11Data
end
