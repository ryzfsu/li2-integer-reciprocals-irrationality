/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082E0U : Rat := ((11835842710764387603649 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082E0LogArgument : Rat := ((174330462969576157023213560506192260718115201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082E0AtanArgument : Rat := ((11835842710764387603649 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082E0U_exact : q11EdgeS004G030082X = q11EdgeS004G030082E0U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082E0U = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11835842710764387603649 : Int) * 6305973962953478005000 = (11835842710764387603649 : Int) * 6305973962953478005000 := rfl
  have hBridge6 : q11EdgeS004G030082X = q11EdgeS004G030082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G030082E0LogArgument_exact : q11EdgeS004G030082E0U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082E0LogArgument := by
  have hBridge1 : q11EdgeS004G030082E0U = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11835842710764387603649 : Int) * (11835842710764387603649 : Int) * (39765307621447192390648531926018780025000000 : Int) = (140087172673954486993111060506192260718115201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082E0U * q11EdgeS004G030082E0U) = N3.frac (140087172673954486993111060506192260718115201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0U ^ 2) = (q11EdgeS004G030082E0U * q11EdgeS004G030082E0U) := pow_two q11EdgeS004G030082E0U
  have hBridge8 : (q11EdgeS004G030082E0U ^ 2) = N3.frac (140087172673954486993111060506192260718115201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((140087172673954486993111060506192260718115201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (174330462969576157023213560506192260718115201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082E0U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (174330462969576157023213560506192260718115201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082E0LogArgument = N3.frac (174330462969576157023213560506192260718115201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174330462969576157023213560506192260718115201 : Int) * 39765307621447192390648531926018780025000000 = (174330462969576157023213560506192260718115201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082E0U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082E0AtanArgument_exact : q11EdgeS004G030082E0U / q11EdgeS004G030082Y = q11EdgeS004G030082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G030082E0U = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11835842710764387603649 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (11835842710764387603649 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082E0U / q11EdgeS004G030082Y) = N3.frac (11835842710764387603649) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082E0AtanArgument = N3.frac (11835842710764387603649) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11835842710764387603649 : Int) * 5851776678550000000000 = (11835842710764387603649 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082E0U / q11EdgeS004G030082Y) = q11EdgeS004G030082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082E0LogK : Int := 2
def q11EdgeS004G030082E0LogDown : Rat := ((150632535129 : Rat) / 137438953472)
def q11EdgeS004G030082E0LogUp : Rat := ((1205060281033 : Rat) / 1099511627776)
def q11EdgeS004G030082E0LogY : Rat := ((13193581657 : Rat) / 288071488601)
theorem q11EdgeS004G030082E0LogK_exact : logRed q11EdgeS004G030082E0LogArgument = q11EdgeS004G030082E0LogK := by
  have hBridge1 : q11EdgeS004G030082E0LogArgument = N3.frac (174330462969576157023213560506192260718115201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1596742331413470580874013080802686405075199 : Int) * 174330462969576157023213560506192260718115201 + (7000092455673558103852720897802476474601758 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082E0LogArgument.num = (174330462969576157023213560506192260718115201 : Int) ∧ q11EdgeS004G030082E0LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (-1596742331413470580874013080802686405075199) (7000092455673558103852720897802476474601758) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 174330462969576157023213560506192260718115201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (174330462969576157023213560506192260718115201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 174330462969576157023213560506192260718115201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174330462969576157023213560506192260718115201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (174330462969576157023213560506192260718115201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082E0LogArgument / pow2z (2 : Int)) = N3.frac (174330462969576157023213560506192260718115201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (159061230485788769562594127704075120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159061230485788769562594127704075120099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (174330462969576157023213560506192260718115201 : Int) * 3 ≤ (4 : Int) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113253533034426607180735829297723698245654397 rfl
  have hBridge42 : (q11EdgeS004G030082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (159061230485788769562594127704075120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159061230485788769562594127704075120099999999 rfl
  have hInt45 : (2 : Int) * 159061230485788769562594127704075120100000000 ≤ (174330462969576157023213560506192260718115201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204868927937150931944452426110426541954345603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G030082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 174330462969576157023213560506192260718115201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G030082E0LogDown_exact : rdn (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK) = q11EdgeS004G030082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G030082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogArgument = N3.frac (174330462969576157023213560506192260718115201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174330462969576157023213560506192260718115201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (174330462969576157023213560506192260718115201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK) = N3.frac (174330462969576157023213560506192260718115201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159061230485788769562594127704075120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1205060281032 : Int) * 159061230485788769562594127704075120100000000 ≤ (174330462969576157023213560506192260718115201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122030642102949284614457950443075398999422976 rfl
  have hInt18 : (174330462969576157023213560506192260718115201 : Int) * 1099511627776 < ((1205060281032 : Int)+1) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37030588382839484948136177260999721100577023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK)) = N3.frac (1205060281032) 1099511627776 := root129_rdn_cert (1205060281032 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082E0LogDown = N3.frac (150632535129) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205060281032 : Int) * 137438953472 = (150632535129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK)) = q11EdgeS004G030082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082E0LogUp_exact : rup (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK) = q11EdgeS004G030082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G030082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogArgument = N3.frac (174330462969576157023213560506192260718115201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159061230485788769562594127704075120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174330462969576157023213560506192260718115201 : Int) * 1 * (159061230485788769562594127704075120100000000 : Int) = (174330462969576157023213560506192260718115201 : Int) * 39765307621447192390648531926018780025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK) = N3.frac (174330462969576157023213560506192260718115201) (159061230485788769562594127704075120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159061230485788769562594127704075120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1205060281033 : Int)-1) * 159061230485788769562594127704075120100000000 < (174330462969576157023213560506192260718115201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122030642102949284614457950443075398999422975 rfl
  have hInt18 : (174330462969576157023213560506192260718115201 : Int) * 1099511627776 ≤ (1205060281033 : Int) * 159061230485788769562594127704075120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37030588382839484948136177260999721100577024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK)) = N3.frac (1205060281033) 1099511627776 := root129_rup_cert (1205060281033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082E0LogUp = N3.frac (1205060281033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205060281033 : Int) * 1099511627776 = (1205060281033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082E0LogArgument / pow2z q11EdgeS004G030082E0LogK)) = q11EdgeS004G030082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082E0LogY_exact : logCoordinate q11EdgeS004G030082E0LogDown = q11EdgeS004G030082E0LogY := by
  have hBridge1 : q11EdgeS004G030082E0LogDown = N3.frac (150632535129) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((150632535129 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (13193581657 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082E0LogDown - (1 : Rat)) = N3.frac (13193581657) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((150632535129 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (288071488601 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082E0LogDown + (1 : Rat)) = N3.frac (288071488601) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13193581657 : Int) * 137438953472 * (288071488601 : Int) = (13193581657 : Int) * 137438953472 * (288071488601 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082E0LogDown - (1 : Rat)) / (q11EdgeS004G030082E0LogDown + (1 : Rat))) = N3.frac (13193581657) (288071488601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082E0LogDown = ((q11EdgeS004G030082E0LogDown - (1 : Rat)) / (q11EdgeS004G030082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082E0LogDown = N3.frac (13193581657) (288071488601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt23 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13193581657 : Int) * 288071488601 = (13193581657 : Int) * 288071488601 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082E0LogDown = q11EdgeS004G030082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082E0LogH0 : Rat := ((13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228 : Rat) / 13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465)
def q11EdgeS004G030082E0LogH1 : Rat := ((54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787 : Rat) / 164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465)
def q11EdgeS004G030082E0LogH2 : Rat := ((396630557999629020809619832777769278186088056322156611442727778873353568 : Rat) / 1980181049337881307474991252281082188669379078186575742442128426718997465)
def q11EdgeS004G030082E0LogH3 : Rat := ((682881707193631946160325740618347722703207121935 : Rat) / 4772372581741236891776668217879302056311772079893)
def q11EdgeS004G030082E0LogH4 : Rat := ((914403643365216144100052 : Rat) / 8215533071934811220782899)
def q11EdgeS004G030082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082E0LogP1 : Rat := ((174070596939926865649 : Rat) / 82985182544796072937201)
def q11EdgeS004G030082E0LogP2 : Rat := ((30300572719022476283329226376753296191201 : Rat) / 6886540521993126827960560198960031827289714401)
def q11EdgeS004G030082E0LogP3 : Rat := ((5274438780821905327195376991792445432024590511720885742954449 : Rat) / 571480822319734865072147547555867875517858319822965582234380498331601)
def q11EdgeS004G030082E0LogP4 : Rat := ((918124707100769141475940647676964580388401590310940614898500871786829933549822401 : Rat) / 47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801)
def q11EdgeS004G030082E0LogP5 : Rat := ((159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249 : Rat) / 3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001)
def q11EdgeS004G030082E0LogP6 : Rat := ((27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601 : Rat) / 326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201)
theorem q11EdgeS004G030082E0LogH6_exact : hsum (q11EdgeS004G030082E0LogY ^ 2) 6 0 = q11EdgeS004G030082E0LogH6 := by
  have hBridge1 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt2 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge6 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge8 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082E0LogH5_exact : hsum (q11EdgeS004G030082E0LogY ^ 2) 5 1 = q11EdgeS004G030082E0LogH5 := by
  have hBridge1 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt2 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge6 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge8 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174070596939926865649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82985182544796072937201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH6)) = q11EdgeS004G030082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 5 0 q11EdgeS004G030082E0LogH6 q11EdgeS004G030082E0LogH5 q11EdgeS004G030082E0LogH6_exact hBridge32
theorem q11EdgeS004G030082E0LogH4_exact : hsum (q11EdgeS004G030082E0LogY ^ 2) 4 2 = q11EdgeS004G030082E0LogH4 := by
  have hBridge1 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt2 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge6 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge8 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogH4 = N3.frac (914403643365216144100052) (8215533071934811220782899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (912837007992756802309211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174070596939926865649 : Int) * (1 : Int) * (912837007992756802309211 : Int) = (174070596939926865649 : Int) * 82985182544796072937201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH5) = N3.frac (174070596939926865649) (912837007992756802309211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (912837007992756802309211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8215533071934811220782899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 912837007992756802309211 + (174070596939926865649 : Int) * 9) * (8215533071934811220782899 : Int) = (914403643365216144100052 : Int) * 9 * 912837007992756802309211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH5)) = N3.frac (914403643365216144100052) (8215533071934811220782899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8215533071934811220782899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8215533071934811220782899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (914403643365216144100052 : Int) * 8215533071934811220782899 = (914403643365216144100052 : Int) * 8215533071934811220782899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH5)) = q11EdgeS004G030082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 4 1 q11EdgeS004G030082E0LogH5 q11EdgeS004G030082E0LogH4 q11EdgeS004G030082E0LogH5_exact hBridge32
theorem q11EdgeS004G030082E0LogH3_exact : hsum (q11EdgeS004G030082E0LogY ^ 2) 3 3 = q11EdgeS004G030082E0LogH3 := by
  have hBridge1 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt2 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge6 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge8 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogH3 = N3.frac (682881707193631946160325740618347722703207121935) (4772372581741236891776668217879302056311772079893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E0LogH4 = N3.frac (914403643365216144100052) (8215533071934811220782899) := rfl
  have hInt19 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8215533071934811220782899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (681767511677319555968095459697043150901681725699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174070596939926865649 : Int) * (914403643365216144100052 : Int) * (681767511677319555968095459697043150901681725699 : Int) = (159170788044627170318611560186367400217913748 : Int) * 82985182544796072937201 * 8215533071934811220782899 := rfl
  have hBridge23 : ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH4) = N3.frac (159170788044627170318611560186367400217913748) (681767511677319555968095459697043150901681725699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681767511677319555968095459697043150901681725699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4772372581741236891776668217879302056311772079893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 681767511677319555968095459697043150901681725699 + (159170788044627170318611560186367400217913748 : Int) * 7) * (4772372581741236891776668217879302056311772079893 : Int) = (682881707193631946160325740618347722703207121935 : Int) * 7 * 681767511677319555968095459697043150901681725699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH4)) = N3.frac (682881707193631946160325740618347722703207121935) (4772372581741236891776668217879302056311772079893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4772372581741236891776668217879302056311772079893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4772372581741236891776668217879302056311772079893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682881707193631946160325740618347722703207121935 : Int) * 4772372581741236891776668217879302056311772079893 = (682881707193631946160325740618347722703207121935 : Int) * 4772372581741236891776668217879302056311772079893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH4)) = q11EdgeS004G030082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 3 2 q11EdgeS004G030082E0LogH4 q11EdgeS004G030082E0LogH3 q11EdgeS004G030082E0LogH4_exact hBridge32
theorem q11EdgeS004G030082E0LogH2_exact : hsum (q11EdgeS004G030082E0LogY ^ 2) 2 4 = q11EdgeS004G030082E0LogH2 := by
  have hBridge1 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt2 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge6 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge8 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogH2 = N3.frac (396630557999629020809619832777769278186088056322156611442727778873353568) (1980181049337881307474991252281082188669379078186575742442128426718997465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E0LogH3 = N3.frac (682881707193631946160325740618347722703207121935) (4772372581741236891776668217879302056311772079893) := rfl
  have hInt19 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4772372581741236891776668217879302056311772079893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (396036209867576261494998250456216437733875815637315148488425685343799493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174070596939926865649 : Int) * (682881707193631946160325740618347722703207121935 : Int) * (396036209867576261494998250456216437733875815637315148488425685343799493 : Int) = (118869626410551862924316464310568090442448136968292590860418705910815 : Int) * 82985182544796072937201 * 4772372581741236891776668217879302056311772079893 := rfl
  have hBridge23 : ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH3) = N3.frac (118869626410551862924316464310568090442448136968292590860418705910815) (396036209867576261494998250456216437733875815637315148488425685343799493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (396036209867576261494998250456216437733875815637315148488425685343799493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1980181049337881307474991252281082188669379078186575742442128426718997465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 396036209867576261494998250456216437733875815637315148488425685343799493 + (118869626410551862924316464310568090442448136968292590860418705910815 : Int) * 5) * (1980181049337881307474991252281082188669379078186575742442128426718997465 : Int) = (396630557999629020809619832777769278186088056322156611442727778873353568 : Int) * 5 * 396036209867576261494998250456216437733875815637315148488425685343799493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH3)) = N3.frac (396630557999629020809619832777769278186088056322156611442727778873353568) (1980181049337881307474991252281082188669379078186575742442128426718997465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1980181049337881307474991252281082188669379078186575742442128426718997465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1980181049337881307474991252281082188669379078186575742442128426718997465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (396630557999629020809619832777769278186088056322156611442727778873353568 : Int) * 1980181049337881307474991252281082188669379078186575742442128426718997465 = (396630557999629020809619832777769278186088056322156611442727778873353568 : Int) * 1980181049337881307474991252281082188669379078186575742442128426718997465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH3)) = q11EdgeS004G030082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 2 3 q11EdgeS004G030082E0LogH3 q11EdgeS004G030082E0LogH2 q11EdgeS004G030082E0LogH3_exact hBridge32
theorem q11EdgeS004G030082E0LogH1_exact : hsum (q11EdgeS004G030082E0LogY ^ 2) 1 5 = q11EdgeS004G030082E0LogH1 := by
  have hBridge1 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt2 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge6 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge8 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogH1 = N3.frac (54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787) (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E0LogH2 = N3.frac (396630557999629020809619832777769278186088056322156611442727778873353568) (1980181049337881307474991252281082188669379078186575742442128426718997465) := rfl
  have hInt19 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1980181049337881307474991252281082188669379078186575742442128426718997465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174070596939926865649 : Int) * (396630557999629020809619832777769278186088056322156611442727778873353568 : Int) * (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) = (69041717995611708632432135659411599574418337684014264294775286719706753171661307695610785632 : Int) * 82985182544796072937201 * 1980181049337881307474991252281082188669379078186575742442128426718997465 := rfl
  have hBridge23 : ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH2) = N3.frac (69041717995611708632432135659411599574418337684014264294775286719706753171661307695610785632) (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 + (69041717995611708632432135659411599574418337684014264294775286719706753171661307695610785632 : Int) * 3) * (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) = (54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787 : Int) * 3 * 164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH2)) = N3.frac (54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787) (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787 : Int) * 164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 = (54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787 : Int) * 164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH2)) = q11EdgeS004G030082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 1 4 q11EdgeS004G030082E0LogH2 q11EdgeS004G030082E0LogH1 q11EdgeS004G030082E0LogH2_exact hBridge32
theorem q11EdgeS004G030082E0LogH0_exact : hsum (q11EdgeS004G030082E0LogY ^ 2) 0 6 = q11EdgeS004G030082E0LogH0 := by
  have hBridge1 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt2 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge6 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge8 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E0LogH0 = N3.frac (13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228) (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E0LogH1 = N3.frac (54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787) (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465) := rfl
  have hInt19 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174070596939926865649 : Int) * (54844270335012251435017000887014309035457969522893465838129188962433671446211161427505151850787 : Int) * (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) = (9546774875950305389389761289865341481089966165311370939879810742262676174508886021034758432891882075962016243915763 : Int) * 82985182544796072937201 * 164325685851049919179153706254064692307650653555628354721503241027141894079118500359428623195465 := rfl
  have hBridge23 : ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH1) = N3.frac (9546774875950305389389761289865341481089966165311370939879810742262676174508886021034758432891882075962016243915763) (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 + (9546774875950305389389761289865341481089966165311370939879810742262676174508886021034758432891882075962016243915763 : Int) * 1) * (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) = (13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228 : Int) * 1 * 13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH1)) = N3.frac (13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228) (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228 : Int) * 13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 = (13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228 : Int) * 13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082E0LogY ^ 2) * q11EdgeS004G030082E0LogH1)) = q11EdgeS004G030082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 0 5 q11EdgeS004G030082E0LogH1 q11EdgeS004G030082E0LogH0 q11EdgeS004G030082E0LogH1_exact hBridge32
theorem q11EdgeS004G030082E0LogP0_exact : (q11EdgeS004G030082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082E0LogP0 := by
  have hBridge1 : q11EdgeS004G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082E0LogP1_exact : (q11EdgeS004G030082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082E0LogP1 := by
  have hBridge1 : q11EdgeS004G030082E0LogP1 = N3.frac (174070596939926865649) (82985182544796072937201) := rfl
  have hBridge2 : q11EdgeS004G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt4 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge8 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge10 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (174070596939926865649 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 1 * 82985182544796072937201 := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogP0 * (q11EdgeS004G030082E0LogY ^ 2)) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174070596939926865649 : Int) * 82985182544796072937201 = (174070596939926865649 : Int) * 82985182544796072937201 := rfl
  have hBridge19 : (q11EdgeS004G030082E0LogP0 * (q11EdgeS004G030082E0LogY ^ 2)) = q11EdgeS004G030082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 0 q11EdgeS004G030082E0LogP0 q11EdgeS004G030082E0LogP1 q11EdgeS004G030082E0LogP0_exact hBridge19
theorem q11EdgeS004G030082E0LogP2_exact : (q11EdgeS004G030082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082E0LogP2 := by
  have hBridge1 : q11EdgeS004G030082E0LogP2 = N3.frac (30300572719022476283329226376753296191201) (6886540521993126827960560198960031827289714401) := rfl
  have hBridge2 : q11EdgeS004G030082E0LogP1 = N3.frac (174070596939926865649) (82985182544796072937201) := rfl
  have hBridge3 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt4 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge8 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge10 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge9.trans hBridge8
  have hInt11 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6886540521993126827960560198960031827289714401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174070596939926865649 : Int) * (174070596939926865649 : Int) * (6886540521993126827960560198960031827289714401 : Int) = (30300572719022476283329226376753296191201 : Int) * 82985182544796072937201 * 82985182544796072937201 := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogP1 * (q11EdgeS004G030082E0LogY ^ 2)) = N3.frac (30300572719022476283329226376753296191201) (6886540521993126827960560198960031827289714401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6886540521993126827960560198960031827289714401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6886540521993126827960560198960031827289714401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30300572719022476283329226376753296191201 : Int) * 6886540521993126827960560198960031827289714401 = (30300572719022476283329226376753296191201 : Int) * 6886540521993126827960560198960031827289714401 := rfl
  have hBridge19 : (q11EdgeS004G030082E0LogP1 * (q11EdgeS004G030082E0LogY ^ 2)) = q11EdgeS004G030082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 1 q11EdgeS004G030082E0LogP1 q11EdgeS004G030082E0LogP2 q11EdgeS004G030082E0LogP1_exact hBridge19
theorem q11EdgeS004G030082E0LogP3_exact : (q11EdgeS004G030082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082E0LogP3 := by
  have hBridge1 : q11EdgeS004G030082E0LogP3 = N3.frac (5274438780821905327195376991792445432024590511720885742954449) (571480822319734865072147547555867875517858319822965582234380498331601) := rfl
  have hBridge2 : q11EdgeS004G030082E0LogP2 = N3.frac (30300572719022476283329226376753296191201) (6886540521993126827960560198960031827289714401) := rfl
  have hBridge3 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt4 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge8 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge10 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge9.trans hBridge8
  have hInt11 : (6886540521993126827960560198960031827289714401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (571480822319734865072147547555867875517858319822965582234380498331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30300572719022476283329226376753296191201 : Int) * (174070596939926865649 : Int) * (571480822319734865072147547555867875517858319822965582234380498331601 : Int) = (5274438780821905327195376991792445432024590511720885742954449 : Int) * 6886540521993126827960560198960031827289714401 * 82985182544796072937201 := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogP2 * (q11EdgeS004G030082E0LogY ^ 2)) = N3.frac (5274438780821905327195376991792445432024590511720885742954449) (571480822319734865072147547555867875517858319822965582234380498331601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (571480822319734865072147547555867875517858319822965582234380498331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (571480822319734865072147547555867875517858319822965582234380498331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5274438780821905327195376991792445432024590511720885742954449 : Int) * 571480822319734865072147547555867875517858319822965582234380498331601 = (5274438780821905327195376991792445432024590511720885742954449 : Int) * 571480822319734865072147547555867875517858319822965582234380498331601 := rfl
  have hBridge19 : (q11EdgeS004G030082E0LogP2 * (q11EdgeS004G030082E0LogY ^ 2)) = q11EdgeS004G030082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 2 q11EdgeS004G030082E0LogP2 q11EdgeS004G030082E0LogP3 q11EdgeS004G030082E0LogP2_exact hBridge19
theorem q11EdgeS004G030082E0LogP4_exact : (q11EdgeS004G030082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082E0LogP4 := by
  have hBridge1 : q11EdgeS004G030082E0LogP4 = N3.frac (918124707100769141475940647676964580388401590310940614898500871786829933549822401) (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801) := rfl
  have hBridge2 : q11EdgeS004G030082E0LogP3 = N3.frac (5274438780821905327195376991792445432024590511720885742954449) (571480822319734865072147547555867875517858319822965582234380498331601) := rfl
  have hBridge3 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt4 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge8 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge10 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge9.trans hBridge8
  have hInt11 : (571480822319734865072147547555867875517858319822965582234380498331601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5274438780821905327195376991792445432024590511720885742954449 : Int) * (174070596939926865649 : Int) * (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 : Int) = (918124707100769141475940647676964580388401590310940614898500871786829933549822401 : Int) * 571480822319734865072147547555867875517858319822965582234380498331601 * 82985182544796072937201 := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogP3 * (q11EdgeS004G030082E0LogY ^ 2)) = N3.frac (918124707100769141475940647676964580388401590310940614898500871786829933549822401) (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (918124707100769141475940647676964580388401590310940614898500871786829933549822401 : Int) * 47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 = (918124707100769141475940647676964580388401590310940614898500871786829933549822401 : Int) * 47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 := rfl
  have hBridge19 : (q11EdgeS004G030082E0LogP3 * (q11EdgeS004G030082E0LogY ^ 2)) = q11EdgeS004G030082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 3 q11EdgeS004G030082E0LogP3 q11EdgeS004G030082E0LogP4 q11EdgeS004G030082E0LogP3_exact hBridge19
theorem q11EdgeS004G030082E0LogP5_exact : (q11EdgeS004G030082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082E0LogP5 := by
  have hBridge1 : q11EdgeS004G030082E0LogP5 = N3.frac (159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249) (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001) := rfl
  have hBridge2 : q11EdgeS004G030082E0LogP4 = N3.frac (918124707100769141475940647676964580388401590310940614898500871786829933549822401) (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801) := rfl
  have hBridge3 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt4 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge8 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge10 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge9.trans hBridge8
  have hInt11 : (47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918124707100769141475940647676964580388401590310940614898500871786829933549822401 : Int) * (174070596939926865649 : Int) * (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 : Int) = (159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249 : Int) * 47424440361053367728471488096411166611154589770744113916739752100185250816484415688146788801 * 82985182544796072937201 := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogP4 * (q11EdgeS004G030082E0LogY ^ 2)) = N3.frac (159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249) (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249 : Int) * 3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 = (159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249 : Int) * 3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 := rfl
  have hBridge19 : (q11EdgeS004G030082E0LogP4 * (q11EdgeS004G030082E0LogY ^ 2)) = q11EdgeS004G030082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 4 q11EdgeS004G030082E0LogP4 q11EdgeS004G030082E0LogP5 q11EdgeS004G030082E0LogP4_exact hBridge19
theorem q11EdgeS004G030082E0LogP6_exact : (q11EdgeS004G030082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082E0LogP6 := by
  have hBridge1 : q11EdgeS004G030082E0LogP6 = N3.frac (27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601) (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201) := rfl
  have hBridge2 : q11EdgeS004G030082E0LogP5 = N3.frac (159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249) (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001) := rfl
  have hBridge3 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hInt4 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge8 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge10 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge9.trans hBridge8
  have hInt11 : (3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159818515830326394735257421346376778694063307415634059970037945732973748171147054555516513552537603249 : Int) * (174070596939926865649 : Int) * (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 : Int) = (27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601 : Int) * 3935525840446808302606502473153920775469754844399752219822847641360261570038695361245736277944105147545248283086001 * 82985182544796072937201 := rfl
  have hBridge15 : (q11EdgeS004G030082E0LogP5 * (q11EdgeS004G030082E0LogY ^ 2)) = N3.frac (27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601) (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601 : Int) * 326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 = (27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601 : Int) * 326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 := rfl
  have hBridge19 : (q11EdgeS004G030082E0LogP5 * (q11EdgeS004G030082E0LogY ^ 2)) = q11EdgeS004G030082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0LogY ^ 2) 5 q11EdgeS004G030082E0LogP5 q11EdgeS004G030082E0LogP6 q11EdgeS004G030082E0LogP5_exact hBridge19
def q11EdgeS004G030082E0LogPositive : QI := ⟨((1625031837143 : Rat) / 1099511627776), ((1625031837145 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082E0LogPositive_exact : logPos q11EdgeS004G030082E0LogArgument q11EdgeS004G030082E0LogK = q11EdgeS004G030082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082E0LogArgument q11EdgeS004G030082E0LogK q11EdgeS004G030082E0LogDown q11EdgeS004G030082E0LogUp q11EdgeS004G030082E0LogY q11EdgeS004G030082E0LogH0 q11EdgeS004G030082E0LogP6 q11EdgeS004G030082E0LogPositive
    q11EdgeS004G030082E0LogDown_exact q11EdgeS004G030082E0LogUp_exact q11EdgeS004G030082E0LogY_exact q11EdgeS004G030082E0LogH0_exact q11EdgeS004G030082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E0LogDown = N3.frac (150632535129) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G030082E0LogUp = N3.frac (1205060281033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082E0LogY = N3.frac (13193581657) (288071488601) := rfl
  have hBridge7 : q11EdgeS004G030082E0LogH0 = N3.frac (13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228) (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465) := rfl
  have hBridge8 : q11EdgeS004G030082E0LogP6 = N3.frac (27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601) (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (150632535129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150632535128 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (288071488601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288071488600 rfl
  have hInt15 : (0 : Int) * 288071488601 ≤ (13193581657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13193581657 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G030082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13193581657 : Int) * (13646143812024141073920920830768200828483790502010452812626046888055569016358588312737510961509216218320247317136909228 : Int) * (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 : Int) = (180041512687105763714063342141372535669575941489155931850927070222671887770926203697348204077604428134476922355080987348214830796 : Int) * 288071488601 * 13636597037148190768531531069478335487002700535845141441686167077313306340184079426716476203076324336244285300892993465 := rfl
  have hBridge21 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0) = N3.frac (180041512687105763714063342141372535669575941489155931850927070222671887770926203697348204077604428134476922355080987348214830796) (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (180041512687105763714063342141372535669575941489155931850927070222671887770926203697348204077604428134476922355080987348214830796 : Int) * (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 : Int) = (360083025374211527428126684282745071339151882978311863701854140445343775541852407394696408155208856268953844710161974696429661592 : Int) * 1 * 3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) = N3.frac (360083025374211527428126684282745071339151882978311863701854140445343775541852407394696408155208856268953844710161974696429661592) (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (94081362606233017718687321206487794902832713336418485913343226126310308737282790529564345149796683343731756825405228129779042583549215351561882231801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13193581657 : Int) * (27819704452638067063171298451331771505101772744078888560039507843960662380894246816628971607357341355661865916043288893601 : Int) * (94081362606233017718687321206487794902832713336418485913343226126310308737282790529564345149796683343731756825405228129779042583549215351561882231801 : Int) = (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857 : Int) * 288071488601 * 326590330279240371129210323507727326609596955475339217439888936335612144994994754175645796262327633722893287370204309911733619144555223201 := rfl
  have hBridge31 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) = N3.frac (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857) (94081362606233017718687321206487794902832713336418485913343226126310308737282790529564345149796683343731756825405228129779042583549215351561882231801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (288071488601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13193581657 : Int) * (13193581657 : Int) * (82985182544796072937201 : Int) = (174070596939926865649 : Int) * 288071488601 * 288071488601 := rfl
  have hBridge36 : (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) = N3.frac (174070596939926865649) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G030082E0LogY ^ 2) = (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogY) := pow_two q11EdgeS004G030082E0LogY
  have hBridge38 : (q11EdgeS004G030082E0LogY ^ 2) = N3.frac (174070596939926865649) (82985182544796072937201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 82985182544796072937201 - (174070596939926865649 : Int) * 1) * (82985182544796072937201 : Int) = (82811111947856146071552 : Int) * 1 * 82985182544796072937201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2)) = N3.frac (82811111947856146071552) (82985182544796072937201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (94081362606233017718687321206487794902832713336418485913343226126310308737282790529564345149796683343731756825405228129779042583549215351561882231801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (82985182544796072937201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (93884016544591852244254737011079667684524852919188099578234694061224986662699543269653014767391464567567592668192466834232804370684055379826287050752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82811111947856146071552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857 : Int) * 82985182544796072937201 * (93884016544591852244254737011079667684524852919188099578234694061224986662699543269653014767391464567567592668192466834232804370684055379826287050752 : Int) = (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857 : Int) * 94081362606233017718687321206487794902832713336418485913343226126310308737282790529564345149796683343731756825405228129779042583549215351561882231801 * (82811111947856146071552 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))) = N3.frac (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857) (93884016544591852244254737011079667684524852919188099578234694061224986662699543269653014767391464567567592668192466834232804370684055379826287050752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (93884016544591852244254737011079667684524852919188099578234694061224986662699543269653014767391464567567592668192466834232804370684055379826287050752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857 : Int) * (46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 : Int) = (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857 : Int) * 1 * 93884016544591852244254737011079667684524852919188099578234694061224986662699543269653014767391464567567592668192466834232804370684055379826287050752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2)))) = N3.frac (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857) (46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G030082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G030082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G030082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1205060281033 : Int) * 137438953472 - (150632535129 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G030082E0LogUp - q11EdgeS004G030082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1205060281032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (150632535129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1205060281032 : Int) = (1 : Int) * 1099511627776 * (150632535129 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G030082E0LogUp - q11EdgeS004G030082E0LogDown) / q11EdgeS004G030082E0LogDown) = N3.frac (1) (1205060281032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((360083025374211527428126684282745071339151882978311863701854140445343775541852407394696408155208856268953844710161974696429661592 : Int) * 46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 - (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857 : Int) * 3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465) * (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 : Int) = (4969812620797758914786210260338280248380138021866732312657566828331625035615652902663657413481222149939817460596149762924505445830314242619008353268629 : Int) * 3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 * 46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) = N3.frac (4969812620797758914786210260338280248380138021866732312657566828331625035615652902663657413481222149939817460596149762924505445830314242619008353268629) (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G030082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5170633273554019419770918905629969414502439743121254683154157239948027591486834167311154940430504874016788937175860366513199283988002966103523328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4969812620797758914786210260338280248380138021866732312657566828331625035615652902663657413481222149939817460596149762924505445830314242619008353268629 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280) * (5170633273554019419770918905629969414502439743121254683154157239948027591486834167311154940430504874016788937175860366513199283988002966103523328000000000000000000000 : Int) = (7641978015927463621902052476966725760315277375041852066788269413034205934769615874982651430155283732563424694282198616479998020277305649023406514972904172436489612677 : Int) * 54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) + ((q11EdgeS004G030082E0LogK : Rat) * L2.lo)) = N3.frac (7641978015927463621902052476966725760315277375041852066788269413034205934769615874982651430155283732563424694282198616479998020277305649023406514972904172436489612677) (5170633273554019419770918905629969414502439743121254683154157239948027591486834167311154940430504874016788937175860366513199283988002966103523328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((360083025374211527428126684282745071339151882978311863701854140445343775541852407394696408155208856268953844710161974696429661592 : Int) * 46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 + (367041542369486826864592703496363367751026030794461779466684393885387013418136282056706642373603625154347907244302238364565978276857 : Int) * 3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465) * (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 : Int) = (4969812620797759762652173133852850305589283098466111817527697963538335603656602777907658409376033700932161343620523869468171180168484864766418172808299 : Int) * 3928314807943265410524804381990305660260552231067930254719929385431641613081959064815033989393389127161374524207587822073514992465 * 46942008272295926122127368505539833842262426459594049789117347030612493331349771634826507383695732283783796334096233417116402185342027689913143525376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) = N3.frac (4969812620797759762652173133852850305589283098466111817527697963538335603656602777907658409376033700932161343620523869468171180168484864766418172808299) (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1205060281032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (686304044993693603431102666125297570731811424820647183625702985067815567059607420737020456052766718832535250201027210085689171190760025086704819896320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4969812620797759762652173133852850305589283098466111817527697963538335603656602777907658409376033700932161343620523869468171180168484864766418172808299 : Int) * 1205060281032 + (1 : Int) * 54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280) * (686304044993693603431102666125297570731811424820647183625702985067815567059607420737020456052766718832535250201027210085689171190760025086704819896320 : Int) = (62909020516996857202466625186716317759103021641338554944952686309715000766956432786064189146565534282637418431644102614225935614313432509293153627941 : Int) * 54218019554501794671057110623898508087813102560831127506430535820357429797708986238224616028168570787770284765881149596769444524070041981849680771809280 * 1205060281032 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) + ((q11EdgeS004G030082E0LogUp - q11EdgeS004G030082E0LogDown) / q11EdgeS004G030082E0LogDown)) = N3.frac (62909020516996857202466625186716317759103021641338554944952686309715000766956432786064189146565534282637418431644102614225935614313432509293153627941) (686304044993693603431102666125297570731811424820647183625702985067815567059607420737020456052766718832535250201027210085689171190760025086704819896320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G030082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (686304044993693603431102666125297570731811424820647183625702985067815567059607420737020456052766718832535250201027210085689171190760025086704819896320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (65451054095620498984442011463670498917752401811661451685495661265164906221352331231786771397854492076161885280707093247002522582126619824095232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((62909020516996857202466625186716317759103021641338554944952686309715000766956432786064189146565534282637418431644102614225935614313432509293153627941 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 686304044993693603431102666125297570731811424820647183625702985067815567059607420737020456052766718832535250201027210085689171190760025086704819896320) * (65451054095620498984442011463670498917752401811661451685495661265164906221352331231786771397854492076161885280707093247002522582126619824095232000000000000000000000 : Int) = (96733898935844993292304841716862843612978292775655892857436995537281129936697046927360601604990344690285747805579195686432304959762150374680971520857424360747693077 : Int) * 686304044993693603431102666125297570731811424820647183625702985067815567059607420737020456052766718832535250201027210085689171190760025086704819896320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) + ((q11EdgeS004G030082E0LogUp - q11EdgeS004G030082E0LogDown) / q11EdgeS004G030082E0LogDown)) + ((q11EdgeS004G030082E0LogK : Rat) * L2.hi)) = N3.frac (96733898935844993292304841716862843612978292775655892857436995537281129936697046927360601604990344690285747805579195686432304959762150374680971520857424360747693077) (65451054095620498984442011463670498917752401811661451685495661265164906221352331231786771397854492076161885280707093247002522582126619824095232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5170633273554019419770918905629969414502439743121254683154157239948027591486834167311154940430504874016788937175860366513199283988002966103523328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1625031837143 : Int) * 5170633273554019419770918905629969414502439743121254683154157239948027591486834167311154940430504874016788937175860366513199283988002966103523328000000000000000000000 ≤ (7641978015927463621902052476966725760315277375041852066788269413034205934769615874982651430155283732563424694282198616479998020277305649023406514972904172436489612677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4600126698315078763917144305442126573221707302967457156634291673036392445796840365546326495425850366848579239472213002861145490264171977423811265706886013804034916352 rfl
  have hInt114 : (7641978015927463621902052476966725760315277375041852066788269413034205934769615874982651430155283732563424694282198616479998020277305649023406514972904172436489612677 : Int) * 1099511627776 < ((1625031837143 : Int)+1) * 5170633273554019419770918905629969414502439743121254683154157239948027591486834167311154940430504874016788937175860366513199283988002966103523328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570506575238940655853774600187842841280732440153797526519865566911635145689993801764828445004654507168209697703647363652053793723830988679712062293113986195965083647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) + ((q11EdgeS004G030082E0LogK : Rat) * L2.lo))) = N3.frac (1625031837143) 1099511627776 := root129_rdn_cert (1625031837143 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (65451054095620498984442011463670498917752401811661451685495661265164906221352331231786771397854492076161885280707093247002522582126619824095232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1625031837145 : Int)-1) * 65451054095620498984442011463670498917752401811661451685495661265164906221352331231786771397854492076161885280707093247002522582126619824095232000000000000000000000 < (96733898935844993292304841716862843612978292775655892857436995537281129936697046927360601604990344690285747805579195686432304959762150374680971520857424360747693077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52497859528109728370716419247638377792229226280193146586775983025679962376848687701733856661061938227781545141395861504152509083238319020147586100492255529116106751 rfl
  have hInt118 : (96733898935844993292304841716862843612978292775655892857436995537281129936697046927360601604990344690285747805579195686432304959762150374680971520857424360747693077 : Int) * 1099511627776 ≤ (1625031837145 : Int) * 65451054095620498984442011463670498917752401811661451685495661265164906221352331231786771397854492076161885280707093247002522582126619824095232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12953194567510770613725592216032121125523175531468305098719678239484943844503643530052914736792553848380340139311231742850013498888300803947645899507744470883893248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) + ((q11EdgeS004G030082E0LogUp - q11EdgeS004G030082E0LogDown) / q11EdgeS004G030082E0LogDown)) + ((q11EdgeS004G030082E0LogK : Rat) * L2.hi))) = N3.frac (1625031837145) 1099511627776 := root129_rup_cert (1625031837145 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G030082E0LogPositive.lo = N3.frac (1625031837143) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G030082E0LogPositive.hi = N3.frac (1625031837145) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1625031837143 : Int) * 1099511627776 = (1625031837143 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) + ((q11EdgeS004G030082E0LogK : Rat) * L2.lo))) = q11EdgeS004G030082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1625031837145 : Int) * 1099511627776 = (1625031837145 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082E0LogY * q11EdgeS004G030082E0LogP6) / ((1 : Rat) - (q11EdgeS004G030082E0LogY ^ 2))))) + ((q11EdgeS004G030082E0LogUp - q11EdgeS004G030082E0LogDown) / q11EdgeS004G030082E0LogDown)) + ((q11EdgeS004G030082E0LogK : Rat) * L2.hi))) = q11EdgeS004G030082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G030082E0LogValue : QI := ⟨((1625031837143 : Rat) / 1099511627776), ((1625031837145 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082E0LogValue_exact : logI q11EdgeS004G030082E0LogArgument = q11EdgeS004G030082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082E0LogArgument q11EdgeS004G030082E0LogK q11EdgeS004G030082E0LogPositive q11EdgeS004G030082E0LogValue q11EdgeS004G030082E0LogK_exact q11EdgeS004G030082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E0LogArgument = N3.frac (174330462969576157023213560506192260718115201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (174330462969576157023213560506192260718115201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174330462969576157023213560506192260718115200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082E0LogPositive.lo = N3.frac (1625031837143) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082E0LogPositive.hi = N3.frac (1625031837145) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G030082E0LogValue.lo = N3.frac (1625031837143) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082E0LogValue.hi = N3.frac (1625031837145) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1625031837143 : Int) * 1099511627776 = (1625031837143 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082E0LogPositive.lo = q11EdgeS004G030082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1625031837145 : Int) * 1099511627776 = (1625031837145 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G030082E0LogPositive.hi = q11EdgeS004G030082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082E0AtanMagnitude : Rat := ((11835842710764387603649 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082E0AtanReduced : Rat := ((5851776678550000000000 : Rat) / 11835842710764387603649)
def q11EdgeS004G030082E0AtanRatio : Rat := ((-132289353664387603649 : Rat) / 29523462100078775207298)
def q11EdgeS004G030082E0AtanDown : Rat := ((-4926714967 : Rat) / 1099511627776)
def q11EdgeS004G030082E0AtanUp : Rat := ((-2463357483 : Rat) / 549755813888)
def q11EdgeS004G030082E0AtanIndex : Nat := 2
theorem q11EdgeS004G030082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082E0AtanArgument = q11EdgeS004G030082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082E0AtanArgument = N3.frac (11835842710764387603649) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (11835842710764387603649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11835842710764387603649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082E0AtanMagnitude = N3.frac (11835842710764387603649) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11835842710764387603649 : Int) * 5851776678550000000000 = (11835842710764387603649 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082E0AtanArgument = q11EdgeS004G030082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082E0AtanMagnitude = q11EdgeS004G030082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G030082E0AtanMagnitude = N3.frac (11835842710764387603649) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (11835842710764387603649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5984066032214387603648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (11835842710764387603649 : Int) = (5851776678550000000000 : Int) * 1 * (11835842710764387603649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082E0AtanMagnitude) = N3.frac (5851776678550000000000) (11835842710764387603649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082E0AtanReduced = N3.frac (5851776678550000000000) (11835842710764387603649) := rfl
  have hInt14 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 11835842710764387603649 = (5851776678550000000000 : Int) * 11835842710764387603649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082E0AtanMagnitude) = q11EdgeS004G030082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082E0AtanIndex_exact : atIdx q11EdgeS004G030082E0AtanReduced = q11EdgeS004G030082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G030082E0AtanReduced = N3.frac (5851776678550000000000) (11835842710764387603649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11835842710764387603649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11835842710764387603648 rfl
  have hInt12 : (1 : Int) * 11835842710764387603649 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34978370717635612396351 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11835842710764387603649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11835842710764387603648 rfl
  have hInt24 : (3 : Int) * 11835842710764387603649 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11306685296106837189053 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11835842710764387603649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11835842710764387603648 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5851776678550000000000 : Int) * 8 < (5 : Int) * 11835842710764387603649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12365000125421938018244 rfl
  have hBridge37 : q11EdgeS004G030082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G030082E0AtanIndex]
theorem q11EdgeS004G030082E0AtanRatio_exact : (q11EdgeS004G030082E0AtanReduced - (q11EdgeS004G030082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082E0AtanReduced * ((q11EdgeS004G030082E0AtanIndex : Rat) / 4)) = q11EdgeS004G030082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G030082E0AtanReduced = N3.frac (5851776678550000000000) (11835842710764387603649) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G030082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23671685421528775207298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 2 - (1 : Int) * 11835842710764387603649) * (23671685421528775207298 : Int) = (-132289353664387603649 : Int) * 11835842710764387603649 * 2 := rfl
  have hBridge16 : (q11EdgeS004G030082E0AtanReduced - ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-132289353664387603649) (23671685421528775207298) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (1 : Int) * (11835842710764387603649 : Int) = (2925888339275000000000 : Int) * 11835842710764387603649 * 2 := rfl
  have hBridge22 : (q11EdgeS004G030082E0AtanReduced * ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2925888339275000000000) (11835842710764387603649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11835842710764387603649 + (2925888339275000000000 : Int) * 1) * (11835842710764387603649 : Int) = (14761731050039387603649 : Int) * 1 * 11835842710764387603649 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082E0AtanReduced * ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14761731050039387603649) (11835842710764387603649) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23671685421528775207298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11835842710764387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29523462100078775207298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14761731050039387603649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-132289353664387603649 : Int) * 11835842710764387603649 * (29523462100078775207298 : Int) = (-132289353664387603649 : Int) * 23671685421528775207298 * (14761731050039387603649 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082E0AtanReduced - ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082E0AtanReduced * ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-132289353664387603649) (29523462100078775207298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082E0AtanRatio = N3.frac (-132289353664387603649) (29523462100078775207298) := rfl
  have hInt35 : (29523462100078775207298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29523462100078775207298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-132289353664387603649 : Int) * 29523462100078775207298 = (-132289353664387603649 : Int) * 29523462100078775207298 := rfl
  have hBridge38 : ((q11EdgeS004G030082E0AtanReduced - ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082E0AtanReduced * ((q11EdgeS004G030082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082E0AtanDown_exact : rdn q11EdgeS004G030082E0AtanRatio = q11EdgeS004G030082E0AtanDown := by
  have hBridge1 : q11EdgeS004G030082E0AtanRatio = N3.frac (-132289353664387603649) (29523462100078775207298) := rfl
  have hInt2 : 0 < (29523462100078775207298 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-4926714967 : Int) * 29523462100078775207298 ≤ (-132289353664387603649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21149589202515676874542 rfl
  have hInt4 : (-132289353664387603649 : Int) * 1099511627776 < ((-4926714967 : Int)+1) * 29523462100078775207298 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8373872897563098332755 rfl
  have hBridge5 : (rdn q11EdgeS004G030082E0AtanRatio) = N3.frac (-4926714967) 1099511627776 := root129_rdn_cert (-4926714967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4926714967 : Int) * 1099511627776 = (-4926714967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082E0AtanRatio) = q11EdgeS004G030082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082E0AtanUp_exact : rup q11EdgeS004G030082E0AtanRatio = q11EdgeS004G030082E0AtanUp := by
  have hBridge1 : q11EdgeS004G030082E0AtanRatio = N3.frac (-132289353664387603649) (29523462100078775207298) := rfl
  have hInt2 : 0 < (29523462100078775207298 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-4926714966 : Int)-1) * 29523462100078775207298 < (-132289353664387603649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21149589202515676874541 rfl
  have hInt4 : (-132289353664387603649 : Int) * 1099511627776 ≤ (-4926714966 : Int) * 29523462100078775207298 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8373872897563098332756 rfl
  have hBridge5 : (rup q11EdgeS004G030082E0AtanRatio) = N3.frac (-4926714966) 1099511627776 := root129_rup_cert (-4926714966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082E0AtanUp = N3.frac (-2463357483) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4926714966 : Int) * 549755813888 = (-2463357483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082E0AtanRatio) = q11EdgeS004G030082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082E0AtanH0 : Rat := ((8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G030082E0AtanH1 : Rat := ((2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G030082E0AtanH2 : Rat := ((1224407456373142868163616952164226753670551651931509586782110041044749333813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G030082E0AtanH3 : Rat := ((144686402669779689970027504523566697891185387711519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082E0AtanH4 : Rat := ((13297965563077626365468135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082E0AtanP1 : Rat := ((24272520366061811089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082E0AtanP2 : Rat := ((589155244920885395789198097758723365921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082E0AtanP3 : Rat := ((14300282681114325155323903115814998202336737997583322497969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082E0AtanP4 : Rat := ((347103902617788456952473067876581065153790879997766730234236850668491664178241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082E0AtanP5 : Rat := ((8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082E0AtanP6 : Rat := ((204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082E0AtanH6_exact : hsum (-q11EdgeS004G030082E0AtanDown ^ 2) 6 0 = q11EdgeS004G030082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge8 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (-24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082E0AtanH5_exact : hsum (-q11EdgeS004G030082E0AtanDown ^ 2) 5 1 = q11EdgeS004G030082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge8 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (-24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24272520366061811089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH6)) = q11EdgeS004G030082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E0AtanDown ^ 2) 5 0 q11EdgeS004G030082E0AtanH6 q11EdgeS004G030082E0AtanH5 q11EdgeS004G030082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ffe601a9022aa61c : q11EdgeS004G030082E0AtanH4 = N3.frac (13297965563077626365468135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanH4_exact : hsum (-q11EdgeS004G030082E0AtanDown ^ 2) 4 2 = q11EdgeS004G030082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge8 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (-24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E0AtanH4 = N3.frac (13297965563077626365468135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffe601a9022aa61c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24272520366061811089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-24272520366061811089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH5) = N3.frac (-24272520366061811089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-24272520366061811089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297965563077626365468135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH5)) = N3.frac (13297965563077626365468135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297965563077626365468135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297965563077626365468135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH5)) = q11EdgeS004G030082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E0AtanDown ^ 2) 4 1 q11EdgeS004G030082E0AtanH5 q11EdgeS004G030082E0AtanH4 q11EdgeS004G030082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e9c5ee07300c0ef : q11EdgeS004G030082E0AtanH3 = N3.frac (144686402669779689970027504523566697891185387711519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanH3_exact : hsum (-q11EdgeS004G030082E0AtanDown ^ 2) 3 3 = q11EdgeS004G030082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge8 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (-24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E0AtanH3 = N3.frac (144686402669779689970027504523566697891185387711519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e9c5ee07300c0ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E0AtanH4 = N3.frac (13297965563077626365468135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffe601a9022aa61c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-24272520366061811089 : Int) * (13297965563077626365468135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-322775139956990305327702192188722107419149015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH4) = N3.frac (-322775139956990305327702192188722107419149015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-322775139956990305327702192188722107419149015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686402669779689970027504523566697891185387711519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH4)) = N3.frac (144686402669779689970027504523566697891185387711519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686402669779689970027504523566697891185387711519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686402669779689970027504523566697891185387711519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH4)) = q11EdgeS004G030082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E0AtanDown ^ 2) 3 2 q11EdgeS004G030082E0AtanH4 q11EdgeS004G030082E0AtanH3 q11EdgeS004G030082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82d457aef1767e10 : q11EdgeS004G030082E0AtanH2 = N3.frac (1224407456373142868163616952164226753670551651931509586782110041044749333813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanH2_exact : hsum (-q11EdgeS004G030082E0AtanDown ^ 2) 2 4 = q11EdgeS004G030082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge8 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (-24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E0AtanH2 = N3.frac (1224407456373142868163616952164226753670551651931509586782110041044749333813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82d457aef1767e10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E0AtanH3 = N3.frac (144686402669779689970027504523566697891185387711519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e9c5ee07300c0ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24272520366061811089 : Int) * (144686402669779689970027504523566697891185387711519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3511903655494447521643170123155559578937720658870239232611290207234191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH3) = N3.frac (-3511903655494447521643170123155559578937720658870239232611290207234191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3511903655494447521643170123155559578937720658870239232611290207234191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224407456373142868163616952164226753670551651931509586782110041044749333813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH3)) = N3.frac (1224407456373142868163616952164226753670551651931509586782110041044749333813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224407456373142868163616952164226753670551651931509586782110041044749333813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224407456373142868163616952164226753670551651931509586782110041044749333813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH3)) = q11EdgeS004G030082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E0AtanDown ^ 2) 2 3 q11EdgeS004G030082E0AtanH3 q11EdgeS004G030082E0AtanH2 q11EdgeS004G030082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d78b73e80f6d6c0 : q11EdgeS004G030082E0AtanH1 = N3.frac (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanH1_exact : hsum (-q11EdgeS004G030082E0AtanDown ^ 2) 1 5 = q11EdgeS004G030082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge8 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (-24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E0AtanH1 = N3.frac (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d78b73e80f6d6c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E0AtanH2 = N3.frac (1224407456373142868163616952164226753670551651931509586782110041044749333813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82d457aef1767e10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-24272520366061811089 : Int) * (1224407456373142868163616952164226753670551651931509586782110041044749333813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-29719454921175048721187189442662818249102661988449821227129645936684716349695785589613006052357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH2) = N3.frac (-29719454921175048721187189442662818249102661988449821227129645936684716349695785589613006052357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-29719454921175048721187189442662818249102661988449821227129645936684716349695785589613006052357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH2)) = N3.frac (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH2)) = q11EdgeS004G030082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E0AtanDown ^ 2) 1 4 q11EdgeS004G030082E0AtanH2 q11EdgeS004G030082E0AtanH1 q11EdgeS004G030082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4ccbd548f7c86b5d : q11EdgeS004G030082E0AtanH0 = N3.frac (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanH0_exact : hsum (-q11EdgeS004G030082E0AtanDown ^ 2) 0 6 = q11EdgeS004G030082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge8 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (-24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E0AtanH0 = N3.frac (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ccbd548f7c86b5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E0AtanH1 = N3.frac (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d78b73e80f6d6c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-24272520366061811089 : Int) * (2467035307033729970117528883436390029547874620659945499467605927388727098560290139490931597405692923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-59881164733769763887551495445987918975994285831938147804215960159807937341215483837948439936020490625519725272370223147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH1) = N3.frac (-59881164733769763887551495445987918975994285831938147804215960159807937341215483837948439936020490625519725272370223147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-59881164733769763887551495445987918975994285831938147804215960159807937341215483837948439936020490625519725272370223147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH1)) = N3.frac (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082E0AtanDown ^ 2)) * q11EdgeS004G030082E0AtanH1)) = q11EdgeS004G030082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E0AtanDown ^ 2) 0 5 q11EdgeS004G030082E0AtanH1 q11EdgeS004G030082E0AtanH0 q11EdgeS004G030082E0AtanH1_exact hBridge33
theorem q11EdgeS004G030082E0AtanP0_exact : (q11EdgeS004G030082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f066060d9c3ba96f : q11EdgeS004G030082E0AtanP1 = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanP1_exact : (q11EdgeS004G030082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G030082E0AtanP1 = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f066060d9c3ba96f
  have hBridge2 : q11EdgeS004G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge10 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24272520366061811089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0AtanP0 * (q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24272520366061811089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (24272520366061811089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E0AtanP0 * (q11EdgeS004G030082E0AtanDown ^ 2)) = q11EdgeS004G030082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0AtanDown ^ 2) 0 q11EdgeS004G030082E0AtanP0 q11EdgeS004G030082E0AtanP1 q11EdgeS004G030082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fec5466d7f17fa12 : q11EdgeS004G030082E0AtanP2 = N3.frac (589155244920885395789198097758723365921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanP2_exact : (q11EdgeS004G030082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G030082E0AtanP2 = N3.frac (589155244920885395789198097758723365921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fec5466d7f17fa12
  have hBridge2 : q11EdgeS004G030082E0AtanP1 = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f066060d9c3ba96f
  have hBridge3 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge10 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24272520366061811089 : Int) * (24272520366061811089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (589155244920885395789198097758723365921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0AtanP1 * (q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (589155244920885395789198097758723365921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589155244920885395789198097758723365921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (589155244920885395789198097758723365921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E0AtanP1 * (q11EdgeS004G030082E0AtanDown ^ 2)) = q11EdgeS004G030082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0AtanDown ^ 2) 1 q11EdgeS004G030082E0AtanP1 q11EdgeS004G030082E0AtanP2 q11EdgeS004G030082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8b37974741fabf2 : q11EdgeS004G030082E0AtanP3 = N3.frac (14300282681114325155323903115814998202336737997583322497969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanP3_exact : (q11EdgeS004G030082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G030082E0AtanP3 = N3.frac (14300282681114325155323903115814998202336737997583322497969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8b37974741fabf2
  have hBridge2 : q11EdgeS004G030082E0AtanP2 = N3.frac (589155244920885395789198097758723365921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fec5466d7f17fa12
  have hBridge3 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge10 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589155244920885395789198097758723365921 : Int) * (24272520366061811089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14300282681114325155323903115814998202336737997583322497969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0AtanP2 * (q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (14300282681114325155323903115814998202336737997583322497969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14300282681114325155323903115814998202336737997583322497969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14300282681114325155323903115814998202336737997583322497969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E0AtanP2 * (q11EdgeS004G030082E0AtanDown ^ 2)) = q11EdgeS004G030082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0AtanDown ^ 2) 2 q11EdgeS004G030082E0AtanP2 q11EdgeS004G030082E0AtanP3 q11EdgeS004G030082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_424089f60239e76c : q11EdgeS004G030082E0AtanP4 = N3.frac (347103902617788456952473067876581065153790879997766730234236850668491664178241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanP4_exact : (q11EdgeS004G030082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G030082E0AtanP4 = N3.frac (347103902617788456952473067876581065153790879997766730234236850668491664178241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_424089f60239e76c
  have hBridge2 : q11EdgeS004G030082E0AtanP3 = N3.frac (14300282681114325155323903115814998202336737997583322497969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8b37974741fabf2
  have hBridge3 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge10 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14300282681114325155323903115814998202336737997583322497969 : Int) * (24272520366061811089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (347103902617788456952473067876581065153790879997766730234236850668491664178241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0AtanP3 * (q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (347103902617788456952473067876581065153790879997766730234236850668491664178241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347103902617788456952473067876581065153790879997766730234236850668491664178241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (347103902617788456952473067876581065153790879997766730234236850668491664178241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E0AtanP3 * (q11EdgeS004G030082E0AtanDown ^ 2)) = q11EdgeS004G030082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0AtanDown ^ 2) 3 q11EdgeS004G030082E0AtanP3 q11EdgeS004G030082E0AtanP4 q11EdgeS004G030082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7323a2e86b0d511d : q11EdgeS004G030082E0AtanP5 = N3.frac (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanP5_exact : (q11EdgeS004G030082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G030082E0AtanP5 = N3.frac (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7323a2e86b0d511d
  have hBridge2 : q11EdgeS004G030082E0AtanP4 = N3.frac (347103902617788456952473067876581065153790879997766730234236850668491664178241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_424089f60239e76c
  have hBridge3 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge10 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347103902617788456952473067876581065153790879997766730234236850668491664178241 : Int) * (24272520366061811089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0AtanP4 * (q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E0AtanP4 * (q11EdgeS004G030082E0AtanDown ^ 2)) = q11EdgeS004G030082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0AtanDown ^ 2) 4 q11EdgeS004G030082E0AtanP4 q11EdgeS004G030082E0AtanP5 q11EdgeS004G030082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_754ccc0ffc5f790c : q11EdgeS004G030082E0AtanP6 = N3.frac (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanP6_exact : (q11EdgeS004G030082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G030082E0AtanP6 = N3.frac (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_754ccc0ffc5f790c
  have hBridge2 : q11EdgeS004G030082E0AtanP5 = N3.frac (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7323a2e86b0d511d
  have hBridge3 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4926714967 : Int) * (-4926714967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24272520366061811089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E0AtanDown ^ 2) = (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanDown) := pow_two q11EdgeS004G030082E0AtanDown
  have hBridge10 : (q11EdgeS004G030082E0AtanDown ^ 2) = N3.frac (24272520366061811089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8425086545429805905475572289396676259963984450084790760898672187482412038091337174306485366314449 : Int) * (24272520366061811089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E0AtanP5 * (q11EdgeS004G030082E0AtanDown ^ 2)) = N3.frac (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E0AtanP5 * (q11EdgeS004G030082E0AtanDown ^ 2)) = q11EdgeS004G030082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E0AtanDown ^ 2) 5 q11EdgeS004G030082E0AtanP5 q11EdgeS004G030082E0AtanP6 q11EdgeS004G030082E0AtanP5_exact hBridge19
def q11EdgeS004G030082E0AtanSeries : QI := ⟨((-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183 : Rat) / (45045 * 2 ^ 520)), ((-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G030082E0AtanShifted : QI := ⟨((6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G030082E0AtanPositive : QI := ⟨((3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901 : Rat) / (859165191650390625 * 2 ^ 520)), ((16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082E0AtanValue : QI := ⟨((1222249570885 : Rat) / 1099511627776), ((1222249570887 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cef992c3b0e14c9b : q11EdgeS004G030082E0AtanSeries.lo = N3.frac (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93553dd9b8474ea9 : q11EdgeS004G030082E0AtanSeries.hi = N3.frac (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanSeries_exact : atser q11EdgeS004G030082E0AtanRatio = q11EdgeS004G030082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082E0AtanRatio q11EdgeS004G030082E0AtanDown q11EdgeS004G030082E0AtanUp q11EdgeS004G030082E0AtanH0 q11EdgeS004G030082E0AtanP6 q11EdgeS004G030082E0AtanSeries
    q11EdgeS004G030082E0AtanDown_exact q11EdgeS004G030082E0AtanUp_exact q11EdgeS004G030082E0AtanH0_exact q11EdgeS004G030082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E0AtanDown = N3.frac (-4926714967) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082E0AtanUp = N3.frac (-2463357483) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082E0AtanH0 = N3.frac (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ccbd548f7c86b5d
  have hBridge7 : q11EdgeS004G030082E0AtanP6 = N3.frac (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_754ccc0ffc5f790c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4926714967 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4926714966 rfl
  have hBridge11 : q11EdgeS004G030082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4926714967 : Int) * (8947435946406404493393872379494990156633454577867427533810430454453184202351013523907883200675741565434778971160297694324693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-44081466593434242882259643678145871906203715001694122172611746260667114410530694915856380494057040484251535419552300006805055960780131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanH0) = N3.frac (-44081466593434242882259643678145871906203715001694122172611746260667114410530694915856380494057040484251535419552300006805055960780131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082E0AtanDown) = N3.frac (4926714967) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4926714967) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4926714967 : Int) * (204498084759778311838375163585962146558790354703799215150400464192292902007937849387948193011958500392822794009124961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1007503774908834408536116203400033098546639985934446445044331122979917006370371755385396151932620753868195438623513879931991287 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082E0AtanDown) * q11EdgeS004G030082E0AtanP6) = N3.frac (1007503774908834408536116203400033098546639985934446445044331122979917006370371755385396151932620753868195438623513879931991287) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1007503774908834408536116203400033098546639985934446445044331122979917006370371755385396151932620753868195438623513879931991287 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1007503774908834408536116203400033098546639985934446445044331122979917006370371755385396151932620753868195438623513879931991287 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082E0AtanDown) * q11EdgeS004G030082E0AtanP6) / (13 : Rat)) = N3.frac (1007503774908834408536116203400033098546639985934446445044331122979917006370371755385396151932620753868195438623513879931991287) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-44081466593434242882259643678145871906203715001694122172611746260667114410530694915856380494057040484251535419552300006805055960780131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1007503774908834408536116203400033098546639985934446445044331122979917006370371755385396151932620753868195438623513879931991287 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanH0) - (((-q11EdgeS004G030082E0AtanDown) * q11EdgeS004G030082E0AtanP6) / (13 : Rat))) = N3.frac (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-44081466593434242882259643678145871906203715001694122172611746260667114410530694915856380494057040484251535419552300006805055960780131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1007503774908834408536116203400033098546639985934446445044331122979917006370371755385396151932620753868195438623513879931991287 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-692785900706671037906133215580375088501458482243491589674311936873468505326614903257452829384617006036439153331143625995393887579764237669946543039957279448273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanH0) + (((-q11EdgeS004G030082E0AtanDown) * q11EdgeS004G030082E0AtanP6) / (13 : Rat))) = N3.frac (-692785900706671037906133215580375088501458482243491589674311936873468505326614903257452829384617006036439153331143625995393887579764237669946543039957279448273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2463357483 : Int) * 1099511627776 - (-4926714967 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G030082E0AtanUp - q11EdgeS004G030082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-692785900706671037906133215580375088501458482243491589674311936873468505326614903257452829384617006036439153331143625995393887579764237669946543039957279448273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanH0) + (((-q11EdgeS004G030082E0AtanDown) * q11EdgeS004G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G030082E0AtanUp - q11EdgeS004G030082E0AtanDown)) = N3.frac (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082E0AtanSeries.lo = N3.frac (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cef992c3b0e14c9b
  have hBridge53 : q11EdgeS004G030082E0AtanSeries.hi = N3.frac (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93553dd9b8474ea9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanH0) - (((-q11EdgeS004G030082E0AtanDown) * q11EdgeS004G030082E0AtanP6) / (13 : Rat))) = q11EdgeS004G030082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082E0AtanDown * q11EdgeS004G030082E0AtanH0) + (((-q11EdgeS004G030082E0AtanDown) * q11EdgeS004G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G030082E0AtanUp - q11EdgeS004G030082E0AtanDown)) = q11EdgeS004G030082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_140c53d1bfc05de2 : q11EdgeS004G030082E0AtanShifted.lo = N3.frac (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06653983daf5f3ad : q11EdgeS004G030082E0AtanShifted.hi = N3.frac (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanShifted_exact : atanS q11EdgeS004G030082E0AtanReduced = q11EdgeS004G030082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082E0AtanReduced q11EdgeS004G030082E0AtanRatio q11EdgeS004G030082E0AtanIndex q11EdgeS004G030082E0AtanSeries q11EdgeS004G030082E0AtanShifted
    q11EdgeS004G030082E0AtanIndex_exact q11EdgeS004G030082E0AtanRatio_exact q11EdgeS004G030082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082E0AtanSeries.lo = N3.frac (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cef992c3b0e14c9b
  have hBridge9 : q11EdgeS004G030082E0AtanSeries.hi = N3.frac (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93553dd9b8474ea9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-692785900706671037906133215587357089661576704694646874963874166246396720429140617121610044066867830890585829595964421328286949404070832059607494227885979067183 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G030082E0AtanSeries.lo) = N3.frac (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-692785900566051874457149345517791041285425306001045986337968311383017780080290033282316487026297817623944157490249221883030126251438783605473002228335438470353 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G030082E0AtanSeries.hi) = N3.frac (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082E0AtanShifted.lo = N3.frac (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_140c53d1bfc05de2
  have hBridge21 : q11EdgeS004G030082E0AtanShifted.hi = N3.frac (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06653983daf5f3ad
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G030082E0AtanSeries.lo) = q11EdgeS004G030082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G030082E0AtanSeries.hi) = q11EdgeS004G030082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d8c2b4091332d413 : q11EdgeS004G030082E0AtanPositive.lo = N3.frac (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9aab359086757a9 : q11EdgeS004G030082E0AtanPositive.hi = N3.frac (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E0AtanPositive_exact : atanP q11EdgeS004G030082E0AtanMagnitude = q11EdgeS004G030082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082E0AtanMagnitude q11EdgeS004G030082E0AtanReduced q11EdgeS004G030082E0AtanShifted q11EdgeS004G030082E0AtanPositive
    q11EdgeS004G030082E0AtanReduced_exact q11EdgeS004G030082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E0AtanMagnitude = N3.frac (11835842710764387603649) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (11835842710764387603649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5984066032214387603648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082E0AtanShifted.lo = N3.frac (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_140c53d1bfc05de2
  have hBridge24 : q11EdgeS004G030082E0AtanShifted.hi = N3.frac (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06653983daf5f3ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1354081843162111999605587334797078897135785690870488016272717551553579829526337043702412100500459993670462601587196470994208548800130087953184965662706692761294594944925876531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082E0AtanShifted.hi) = N3.frac (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6770409215797149509555608843158648717543683011061642698306770062969347918495033474899885519154536551899850618789891579513686006928092353744570575310005425904871307458528819713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082E0AtanShifted.lo) = N3.frac (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082E0AtanPositive.lo = N3.frac (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8c2b4091332d413
  have hBridge46 : q11EdgeS004G030082E0AtanPositive.hi = N3.frac (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9aab359086757a9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082E0AtanShifted.hi) = q11EdgeS004G030082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082E0AtanShifted.lo) = q11EdgeS004G030082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082E0AtanValue_exact : atanI q11EdgeS004G030082E0AtanArgument = q11EdgeS004G030082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082E0AtanArgument q11EdgeS004G030082E0AtanMagnitude q11EdgeS004G030082E0AtanPositive q11EdgeS004G030082E0AtanValue
    q11EdgeS004G030082E0AtanMagnitude_exact q11EdgeS004G030082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E0AtanArgument = N3.frac (11835842710764387603649) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (11835842710764387603649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11835842710764387603649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082E0AtanPositive.lo = N3.frac (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8c2b4091332d413
  have hBridge10 : q11EdgeS004G030082E0AtanPositive.hi = N3.frac (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9aab359086757a9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1222249570885 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2432505693748350558900833743315364850240596957615449079141685190554655909071875901260160614152359650442453832674838766760035478713794857148319497441538159034081172486331826176 rfl
  have hInt13 : (3278192752529987386389006390776000794250100871915897295304838913780943601310603286819309089039517476626872763612374147887837294291816331128235788733016296067402389001503325901 : Int) * 1099511627776 < ((1222249570885 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 516491904905283651794048854556619225991375861664747989703812002963151028109095405234177412024047404734779981055680101212168347708393293453424173063730679365918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G030082E0AtanPositive.lo) = N3.frac (1222249570885) 1099511627776 := root129_rdn_cert (1222249570885 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1222249570887 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12162528566015467295331459512000376171480470590593089031479904234959176528225738494813029299878138871982228749025291314702323931438246286370425450523374523005000089241839992831 rfl
  have hInt17 : (16390963762663347420491084724673090594653121867817083461486811584185274162410805607546665601974875082249184657862371691275974053874902713361838292329164222003657204036248913407 : Int) * 1099511627776 ≤ (1222249570887 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2582459427252703758142953477359544209679393505807896312747581732629858157679118037658660831003896403903940319627303025158695200672694466638292902002969668994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G030082E0AtanPositive.hi) = N3.frac (1222249570887) 1099511627776 := root129_rup_cert (1222249570887 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082E0AtanValue.lo = N3.frac (1222249570885) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082E0AtanValue.hi = N3.frac (1222249570887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1222249570885 : Int) * 1099511627776 = (1222249570885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082E0AtanPositive.lo) = q11EdgeS004G030082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1222249570887 : Int) * 1099511627776 = (1222249570887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082E0AtanPositive.hi) = q11EdgeS004G030082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082E0 : EV := ⟨⟨((595545665669 : Rat) / 1099511627776), ((297772832837 : Rat) / 549755813888)⟩, ⟨((1625031837143 : Rat) / 2199023255552), ((1625031837145 : Rat) / 2199023255552)⟩, ⟨((1222249570885 : Rat) / 1099511627776), ((1222249570887 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082E0AtU_exact : edge q11EdgeS004G030082E0U q11EdgeS004G030082Y = q11EdgeS004G030082E0 := by
  refine q11Edge082_exact q11EdgeS004G030082E0U q11EdgeS004G030082Y q11EdgeS004G030082E0LogArgument q11EdgeS004G030082E0AtanArgument q11EdgeS004G030082E0LogValue q11EdgeS004G030082E0AtanValue q11EdgeS004G030082E0
    q11EdgeS004G030082E0LogArgument_exact q11EdgeS004G030082E0AtanArgument_exact q11EdgeS004G030082E0LogValue_exact q11EdgeS004G030082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E0U = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (11835842710764387603649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11835842710764387603649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082E0LogValue.lo = N3.frac (1625031837143) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082E0LogValue.hi = N3.frac (1625031837145) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1625031837143 : Int) * (2199023255552 : Int) = (1625031837143 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.lo) = N3.frac (1625031837143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1625031837145 : Int) * (2199023255552 : Int) = (1625031837145 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.hi) = N3.frac (1625031837145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082E0AtanValue.lo = N3.frac (1222249570885) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082E0AtanValue.hi = N3.frac (1222249570887) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1625031837143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-573991418409 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.lo) - (1 : Rat)) = N3.frac (-573991418409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11835842710764387603649 : Int) * (-573991418409 : Int) * (13866983393440104243676326133760000 : Int) = (-6793672145617474373222746014174441 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.lo) - (1 : Rat))) = N3.frac (-6793672145617474373222746014174441) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (1222249570885 : Int) * (10833580776125081440372129792 : Int) = (11175518022300918881276171875 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.lo) = N3.frac (11175518022300918881276171875) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6793672145617474373222746014174441 : Int) * 10833580776125081440372129792 + (11175518022300918881276171875 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (7510990922927701794810753985825559 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.lo)) = N3.frac (7510990922927701794810753985825559) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1625031837145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-573991418407 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.hi) - (1 : Rat)) = N3.frac (-573991418407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11835842710764387603649 : Int) * (-573991418407 : Int) * (13866983393440104243676326133760000 : Int) = (-6793672145593802687801217238967143 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.hi) - (1 : Rat))) = N3.frac (-6793672145593802687801217238967143) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (1222249570887 : Int) * (10833580776125081440372129792 : Int) = (11175518022319205683396640625 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.hi) = N3.frac (11175518022319205683396640625) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6793672145593802687801217238967143 : Int) * 10833580776125081440372129792 + (11175518022319205683396640625 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (7510990922974780586946482761032857 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.hi)) = N3.frac (7510990922974780586946482761032857) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (595545665669 : Int) * 13866983393440104243676326133760000 ≤ (7510990922927701794810753985825559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11742550294119433718500073389686784 rfl
  have hInt80 : (7510990922927701794810753985825559 : Int) * 1099511627776 < ((595545665669 : Int)+1) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2124433099320670525176252744073215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.lo))) = N3.frac (595545665669) 1099511627776 := root129_rdn_cert (595545665669 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((595545665674 : Int)-1) * 13866983393440104243676326133760000 < (7510990922974780586946482761032857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038296095242109900013784669356031 rfl
  have hInt84 : (7510990922974780586946482761032857 : Int) * 1099511627776 ≤ (595545665674 : Int) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5828687298197994343662541464403968 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.hi))) = N3.frac (595545665674) 1099511627776 := root129_rup_cert (595545665674 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082E0.g.lo = N3.frac (595545665669) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (595545665669 : Int) * 1099511627776 = (595545665669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.lo))) = q11EdgeS004G030082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082E0.g.hi = N3.frac (297772832837) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (595545665674 : Int) * 549755813888 = (297772832837 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E0AtanValue.hi))) = q11EdgeS004G030082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082E0.l.lo = N3.frac (1625031837143) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1625031837143 : Int) * 2199023255552 = (1625031837143 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.lo) = q11EdgeS004G030082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082E0.l.hi = N3.frac (1625031837145) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1625031837145 : Int) * 2199023255552 = (1625031837145 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E0LogValue.hi) = q11EdgeS004G030082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082E0.a.lo = N3.frac (1222249570885) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1222249570885 : Int) * 1099511627776 = (1222249570885 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082E0AtanValue.lo = q11EdgeS004G030082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082E0.a.hi = N3.frac (1222249570887) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1222249570887 : Int) * 1099511627776 = (1222249570887 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082E0AtanValue.hi = q11EdgeS004G030082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082E0_exact : edge (q11EdgeS004G030082X) q11EdgeS004G030082Y = q11EdgeS004G030082E0 := by
  rw [q11EdgeS004G030082E0U_exact]
  exact q11EdgeS004G030082E0AtU_exact

end Li2Lean.P0.Q11Data
end
