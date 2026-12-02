/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082E2U : Rat := ((3241783124507401049 : Rat) / 8004379534691005000)
def q11EdgeS000G030082E2LogArgument : Rat := ((10692891569325762255753649976526300401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082E2AtanArgument : Rat := ((3241783124507401049 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082E2U_exact : q11EdgeS000G030082X - 2 = q11EdgeS000G030082E2U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 1 - (2 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (3241783124507401049 : Int) * 8004379534691005000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082X - (2 : Rat)) = N3.frac (3241783124507401049) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082E2U = N3.frac (3241783124507401049) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3241783124507401049 : Int) * 8004379534691005000 = (3241783124507401049 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X - (2 : Rat)) = q11EdgeS000G030082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082E2LogArgument_exact : q11EdgeS000G030082E2U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082E2LogArgument := by
  have hBridge1 : q11EdgeS000G030082E2U = N3.frac (3241783124507401049) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3241783124507401049 : Int) * (3241783124507401049 : Int) * (64070091735380189716260827910025000000 : Int) = (10509157826340967691753649976526300401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082E2U * q11EdgeS000G030082E2U) = N3.frac (10509157826340967691753649976526300401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2U ^ 2) = (q11EdgeS000G030082E2U * q11EdgeS000G030082E2U) := pow_two q11EdgeS000G030082E2U
  have hBridge8 : (q11EdgeS000G030082E2U ^ 2) = N3.frac (10509157826340967691753649976526300401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((10509157826340967691753649976526300401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (10692891569325762255753649976526300401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082E2U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (10692891569325762255753649976526300401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082E2LogArgument = N3.frac (10692891569325762255753649976526300401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10692891569325762255753649976526300401 : Int) * 64070091735380189716260827910025000000 = (10692891569325762255753649976526300401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082E2U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082E2AtanArgument_exact : q11EdgeS000G030082E2U / q11EdgeS000G030082Y = q11EdgeS000G030082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G030082E2U = N3.frac (3241783124507401049) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3241783124507401049 : Int) * 1600875906938201 * (428641742000000000 : Int) = (3241783124507401049 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082E2U / q11EdgeS000G030082Y) = N3.frac (3241783124507401049) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082E2AtanArgument = N3.frac (3241783124507401049) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3241783124507401049 : Int) * 428641742000000000 = (3241783124507401049 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082E2U / q11EdgeS000G030082Y) = q11EdgeS000G030082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082E2LogK : Int := -2
def q11EdgeS000G030082E2LogDown : Rat := ((734006042231 : Rat) / 1099511627776)
def q11EdgeS000G030082E2LogUp : Rat := ((91750755279 : Rat) / 137438953472)
def q11EdgeS000G030082E2LogY : Rat := ((-365505585545 : Rat) / 1833517670007)
theorem q11EdgeS000G030082E2LogK_exact : logRed q11EdgeS000G030082E2LogArgument = q11EdgeS000G030082E2LogK := by
  have hBridge1 : q11EdgeS000G030082E2LogArgument = N3.frac (10692891569325762255753649976526300401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6432641508372888058509198796275140399 : Int) * 10692891569325762255753649976526300401 + (1073567030892705967691460597858899693 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082E2LogArgument.num = (10692891569325762255753649976526300401 : Int) ∧ q11EdgeS000G030082E2LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-6432641508372888058509198796275140399) (1073567030892705967691460597858899693) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 10692891569325762255753649976526300401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10692891569325762255753649976526300401 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10692891569325762255753649976526300401 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64070091735380189716260827910025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64070091735380189716260827910025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64070091735380189716260827910025000000 = 125 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10692891569325762255753649976526300401 : Int) * 4 * (16017522933845047429065206977506250000 : Int) = (10692891569325762255753649976526300401 : Int) * 64070091735380189716260827910025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G030082E2LogArgument / pow2z (-2 : Int)) = N3.frac (10692891569325762255753649976526300401) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (16017522933845047429065206977506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16017522933845047429065206977506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (10692891569325762255753649976526300401 : Int) * 3 ≤ (4 : Int) * 16017522933845047429065206977506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31991417027402902948999877980446098797 rfl
  have hBridge43 : (q11EdgeS000G030082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (16017522933845047429065206977506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16017522933845047429065206977506249999 rfl
  have hInt46 : (2 : Int) * 16017522933845047429065206977506250000 ≤ (10692891569325762255753649976526300401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43628840287191909130535974566401203 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (123 : Int) - 125 = -2 := rfl
  have he : (Nat.log2 q11EdgeS000G030082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10692891569325762255753649976526300401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G030082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS000G030082E2LogDown_exact : rdn (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK) = q11EdgeS000G030082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G030082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G030082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G030082E2LogArgument = N3.frac (10692891569325762255753649976526300401) (64070091735380189716260827910025000000) := rfl
  have hInt11 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10692891569325762255753649976526300401 : Int) * 4 * (16017522933845047429065206977506250000 : Int) = (10692891569325762255753649976526300401 : Int) * 64070091735380189716260827910025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK) = N3.frac (10692891569325762255753649976526300401) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16017522933845047429065206977506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (734006042231 : Int) * 16017522933845047429065206977506250000 ≤ (10692891569325762255753649976526300401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5757106207043017759568339412227788176 rfl
  have hInt19 : (10692891569325762255753649976526300401 : Int) * 1099511627776 < ((734006042231 : Int)+1) * 16017522933845047429065206977506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10260416726802029669496867565278461823 rfl
  have hBridge20 : (rdn (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK)) = N3.frac (734006042231) 1099511627776 := root129_rdn_cert (734006042231 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G030082E2LogDown = N3.frac (734006042231) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (734006042231 : Int) * 1099511627776 = (734006042231 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK)) = q11EdgeS000G030082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G030082E2LogUp_exact : rup (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK) = q11EdgeS000G030082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G030082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G030082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G030082E2LogArgument = N3.frac (10692891569325762255753649976526300401) (64070091735380189716260827910025000000) := rfl
  have hInt18 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16017522933845047429065206977506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10692891569325762255753649976526300401 : Int) * 4 * (16017522933845047429065206977506250000 : Int) = (10692891569325762255753649976526300401 : Int) * 64070091735380189716260827910025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK) = N3.frac (10692891569325762255753649976526300401) (16017522933845047429065206977506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16017522933845047429065206977506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((734006042232 : Int)-1) * 16017522933845047429065206977506250000 < (10692891569325762255753649976526300401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5757106207043017759568339412227788175 rfl
  have hInt26 : (10692891569325762255753649976526300401 : Int) * 1099511627776 ≤ (734006042232 : Int) * 16017522933845047429065206977506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10260416726802029669496867565278461824 rfl
  have hBridge27 : (rup (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK)) = N3.frac (734006042232) 1099511627776 := root129_rup_cert (734006042232 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G030082E2LogUp = N3.frac (91750755279) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (734006042232 : Int) * 137438953472 = (91750755279 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G030082E2LogArgument / pow2z q11EdgeS000G030082E2LogK)) = q11EdgeS000G030082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G030082E2LogY_exact : logCoordinate q11EdgeS000G030082E2LogDown = q11EdgeS000G030082E2LogY := by
  have hBridge1 : q11EdgeS000G030082E2LogDown = N3.frac (734006042231) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734006042231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365505585545 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082E2LogDown - (1 : Rat)) = N3.frac (-365505585545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734006042231 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833517670007 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082E2LogDown + (1 : Rat)) = N3.frac (1833517670007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365505585545 : Int) * 1099511627776 * (1833517670007 : Int) = (-365505585545 : Int) * 1099511627776 * (1833517670007 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082E2LogDown - (1 : Rat)) / (q11EdgeS000G030082E2LogDown + (1 : Rat))) = N3.frac (-365505585545) (1833517670007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082E2LogDown = ((q11EdgeS000G030082E2LogDown - (1 : Rat)) / (q11EdgeS000G030082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082E2LogDown = N3.frac (-365505585545) (1833517670007) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt23 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365505585545 : Int) * 1833517670007 = (-365505585545 : Int) * 1833517670007 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082E2LogDown = q11EdgeS000G030082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082E2LogH0 : Rat := ((11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716 : Rat) / 11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391)
def q11EdgeS000G030082E2LogH1 : Rat := ((1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333 : Rat) / 3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559)
def q11EdgeS000G030082E2LogH2 : Rat := ((1003733012198287263311331348130712296807156079449111933890874072152115587616 : Rat) / 4875847041169639683638941011117181129694450728319612461791364842538543064955)
def q11EdgeS000G030082E2LogH3 : Rat := ((42761700004967616748690645550856984799471329878237 : Rat) / 290074711700766202348374972624857341061992976554959)
def q11EdgeS000G030082E2LogH4 : Rat := ((1414148389114378497692732 : Rat) / 12326552502835626540393513)
def q11EdgeS000G030082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082E2LogP1 : Rat := ((133594333064593312947025 : Rat) / 3361787046227898147380049)
def q11EdgeS000G030082E2LogP2 : Rat := ((17847445826973490123008434496122307490456350625 : Rat) / 11301612144185696195391232699669766534882843242401)
def q11EdgeS000G030082E2LogP3 : Rat := ((2384317622160982475272173807417622427390073703942220454451445450640625 : Rat) / 37993613307815374158225514372341671140476239441451525676296349422378257649)
def q11EdgeS000G030082E2LogP4 : Rat := ((318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625 : Rat) / 127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801)
def q11EdgeS000G030082E2LogP5 : Rat := ((42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625 : Rat) / 429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249)
def q11EdgeS000G030082E2LogP6 : Rat := ((5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625 : Rat) / 1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201)
theorem q11EdgeS000G030082E2LogH6_exact : hsum (q11EdgeS000G030082E2LogY ^ 2) 6 0 = q11EdgeS000G030082E2LogH6 := by
  have hBridge1 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt2 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge6 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge8 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082E2LogH5_exact : hsum (q11EdgeS000G030082E2LogY ^ 2) 5 1 = q11EdgeS000G030082E2LogH5 := by
  have hBridge1 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt2 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge6 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge8 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133594333064593312947025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3361787046227898147380049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH6)) = q11EdgeS000G030082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 5 0 q11EdgeS000G030082E2LogH6 q11EdgeS000G030082E2LogH5 q11EdgeS000G030082E2LogH6_exact hBridge32
theorem q11EdgeS000G030082E2LogH4_exact : hsum (q11EdgeS000G030082E2LogY ^ 2) 4 2 = q11EdgeS000G030082E2LogH4 := by
  have hBridge1 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt2 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge6 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge8 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E2LogH4 = N3.frac (1414148389114378497692732) (12326552502835626540393513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36979657508506879621180539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133594333064593312947025 : Int) * (1 : Int) * (36979657508506879621180539 : Int) = (133594333064593312947025 : Int) * 3361787046227898147380049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH5) = N3.frac (133594333064593312947025) (36979657508506879621180539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36979657508506879621180539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12326552502835626540393513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36979657508506879621180539 + (133594333064593312947025 : Int) * 9) * (12326552502835626540393513 : Int) = (1414148389114378497692732 : Int) * 9 * 36979657508506879621180539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH5)) = N3.frac (1414148389114378497692732) (12326552502835626540393513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12326552502835626540393513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12326552502835626540393513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1414148389114378497692732 : Int) * 12326552502835626540393513 = (1414148389114378497692732 : Int) * 12326552502835626540393513 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH5)) = q11EdgeS000G030082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 4 1 q11EdgeS000G030082E2LogH5 q11EdgeS000G030082E2LogH4 q11EdgeS000G030082E2LogH5_exact hBridge32
theorem q11EdgeS000G030082E2LogH3_exact : hsum (q11EdgeS000G030082E2LogY ^ 2) 3 3 = q11EdgeS000G030082E2LogH3 := by
  have hBridge1 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt2 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge6 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge8 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E2LogH3 = N3.frac (42761700004967616748690645550856984799471329878237) (290074711700766202348374972624857341061992976554959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E2LogH4 = N3.frac (1414148389114378497692732) (12326552502835626540393513) := rfl
  have hInt19 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12326552502835626540393513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41439244528680886049767853232122477294570425222137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133594333064593312947025 : Int) * (1414148389114378497692732 : Int) * (41439244528680886049767853232122477294570425222137 : Int) = (188922210898104385560398902676358214985843522300 : Int) * 3361787046227898147380049 * 12326552502835626540393513 := rfl
  have hBridge23 : ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH4) = N3.frac (188922210898104385560398902676358214985843522300) (41439244528680886049767853232122477294570425222137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41439244528680886049767853232122477294570425222137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290074711700766202348374972624857341061992976554959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41439244528680886049767853232122477294570425222137 + (188922210898104385560398902676358214985843522300 : Int) * 7) * (290074711700766202348374972624857341061992976554959 : Int) = (42761700004967616748690645550856984799471329878237 : Int) * 7 * 41439244528680886049767853232122477294570425222137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH4)) = N3.frac (42761700004967616748690645550856984799471329878237) (290074711700766202348374972624857341061992976554959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290074711700766202348374972624857341061992976554959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290074711700766202348374972624857341061992976554959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42761700004967616748690645550856984799471329878237 : Int) * 290074711700766202348374972624857341061992976554959 = (42761700004967616748690645550856984799471329878237 : Int) * 290074711700766202348374972624857341061992976554959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH4)) = q11EdgeS000G030082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 3 2 q11EdgeS000G030082E2LogH4 q11EdgeS000G030082E2LogH3 q11EdgeS000G030082E2LogH4_exact hBridge32
theorem q11EdgeS000G030082E2LogH2_exact : hsum (q11EdgeS000G030082E2LogY ^ 2) 2 4 = q11EdgeS000G030082E2LogH2 := by
  have hBridge1 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt2 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge6 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge8 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E2LogH2 = N3.frac (1003733012198287263311331348130712296807156079449111933890874072152115587616) (4875847041169639683638941011117181129694450728319612461791364842538543064955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E2LogH3 = N3.frac (42761700004967616748690645550856984799471329878237) (290074711700766202348374972624857341061992976554959) := rfl
  have hInt19 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290074711700766202348374972624857341061992976554959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (975169408233927936727788202223436225938890145663922492358272968507708612991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133594333064593312947025 : Int) * (42761700004967616748690645550856984799471329878237 : Int) * (975169408233927936727788202223436225938890145663922492358272968507708612991 : Int) = (5712720792871865316708629181455214173653186757037888306520220728881394925 : Int) * 3361787046227898147380049 * 290074711700766202348374972624857341061992976554959 := rfl
  have hBridge23 : ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH3) = N3.frac (5712720792871865316708629181455214173653186757037888306520220728881394925) (975169408233927936727788202223436225938890145663922492358272968507708612991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (975169408233927936727788202223436225938890145663922492358272968507708612991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4875847041169639683638941011117181129694450728319612461791364842538543064955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 975169408233927936727788202223436225938890145663922492358272968507708612991 + (5712720792871865316708629181455214173653186757037888306520220728881394925 : Int) * 5) * (4875847041169639683638941011117181129694450728319612461791364842538543064955 : Int) = (1003733012198287263311331348130712296807156079449111933890874072152115587616 : Int) * 5 * 975169408233927936727788202223436225938890145663922492358272968507708612991 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH3)) = N3.frac (1003733012198287263311331348130712296807156079449111933890874072152115587616) (4875847041169639683638941011117181129694450728319612461791364842538543064955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4875847041169639683638941011117181129694450728319612461791364842538543064955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4875847041169639683638941011117181129694450728319612461791364842538543064955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1003733012198287263311331348130712296807156079449111933890874072152115587616 : Int) * 4875847041169639683638941011117181129694450728319612461791364842538543064955 = (1003733012198287263311331348130712296807156079449111933890874072152115587616 : Int) * 4875847041169639683638941011117181129694450728319612461791364842538543064955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH3)) = q11EdgeS000G030082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 2 3 q11EdgeS000G030082E2LogH3 q11EdgeS000G030082E2LogH2 q11EdgeS000G030082E2LogH3_exact hBridge32
theorem q11EdgeS000G030082E2LogH1_exact : hsum (q11EdgeS000G030082E2LogY ^ 2) 1 5 = q11EdgeS000G030082E2LogH1 := by
  have hBridge1 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt2 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge6 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge8 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E2LogH1 = N3.frac (1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333) (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E2LogH2 = N3.frac (1003733012198287263311331348130712296807156079449111933890874072152115587616) (4875847041169639683638941011117181129694450728319612461791364842538543064955) := rfl
  have hInt19 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4875847041169639683638941011117181129694450728319612461791364842538543064955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133594333064593312947025 : Int) * (1003733012198287263311331348130712296807156079449111933890874072152115587616 : Int) * (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) = (26818608467909098251331342747458256109890266438857633121368335573037517710939942383760177710808480 : Int) * 3361787046227898147380049 * 4875847041169639683638941011117181129694450728319612461791364842538543064955 := rfl
  have hBridge23 : ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH2) = N3.frac (26818608467909098251331342747458256109890266438857633121368335573037517710939942383760177710808480) (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 + (26818608467909098251331342747458256109890266438857633121368335573037517710939942383760177710808480 : Int) * 3) * (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) = (1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333 : Int) * 3 * 3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH2)) = N3.frac (1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333) (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333 : Int) * 3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 = (1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333 : Int) * 3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH2)) = q11EdgeS000G030082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 1 4 q11EdgeS000G030082E2LogH2 q11EdgeS000G030082E2LogH1 q11EdgeS000G030082E2LogH2_exact hBridge32
theorem q11EdgeS000G030082E2LogH0_exact : hsum (q11EdgeS000G030082E2LogY ^ 2) 0 6 = q11EdgeS000G030082E2LogH0 := by
  have hBridge1 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt2 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge6 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge8 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082E2LogH0 = N3.frac (11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716) (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082E2LogH1 = N3.frac (1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333) (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559) := rfl
  have hInt19 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133594333064593312947025 : Int) * (1119589236627423757220396970816814441139600817652520572462466114969931156123318791087418570489347333 : Int) * (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) = (149570777373537824287808874634928128430284562450972678937216161425374245048161245957083322892196265685238865674511054034325 : Int) * 3361787046227898147380049 * 3278311884478543976907196884208068555089131653640988818023293338190680915237136546110975178335616559 := rfl
  have hBridge23 : ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH1) = N3.frac (149570777373537824287808874634928128430284562450972678937216161425374245048161245957083322892196265685238865674511054034325) (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 + (149570777373537824287808874634928128430284562450972678937216161425374245048161245957083322892196265685238865674511054034325 : Int) * 1) * (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) = (11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716 : Int) * 1 * 11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH1)) = N3.frac (11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716) (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716 : Int) * 11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 = (11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716 : Int) * 11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082E2LogY ^ 2) * q11EdgeS000G030082E2LogH1)) = q11EdgeS000G030082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 0 5 q11EdgeS000G030082E2LogH1 q11EdgeS000G030082E2LogH0 q11EdgeS000G030082E2LogH1_exact hBridge32
theorem q11EdgeS000G030082E2LogP0_exact : (q11EdgeS000G030082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082E2LogP0 := by
  have hBridge1 : q11EdgeS000G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082E2LogP1_exact : (q11EdgeS000G030082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082E2LogP1 := by
  have hBridge1 : q11EdgeS000G030082E2LogP1 = N3.frac (133594333064593312947025) (3361787046227898147380049) := rfl
  have hBridge2 : q11EdgeS000G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt4 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge8 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge10 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133594333064593312947025 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1 * 3361787046227898147380049 := rfl
  have hBridge15 : (q11EdgeS000G030082E2LogP0 * (q11EdgeS000G030082E2LogY ^ 2)) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133594333064593312947025 : Int) * 3361787046227898147380049 = (133594333064593312947025 : Int) * 3361787046227898147380049 := rfl
  have hBridge19 : (q11EdgeS000G030082E2LogP0 * (q11EdgeS000G030082E2LogY ^ 2)) = q11EdgeS000G030082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 0 q11EdgeS000G030082E2LogP0 q11EdgeS000G030082E2LogP1 q11EdgeS000G030082E2LogP0_exact hBridge19
theorem q11EdgeS000G030082E2LogP2_exact : (q11EdgeS000G030082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082E2LogP2 := by
  have hBridge1 : q11EdgeS000G030082E2LogP2 = N3.frac (17847445826973490123008434496122307490456350625) (11301612144185696195391232699669766534882843242401) := rfl
  have hBridge2 : q11EdgeS000G030082E2LogP1 = N3.frac (133594333064593312947025) (3361787046227898147380049) := rfl
  have hBridge3 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt4 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge8 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge10 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge9.trans hBridge8
  have hInt11 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11301612144185696195391232699669766534882843242401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133594333064593312947025 : Int) * (133594333064593312947025 : Int) * (11301612144185696195391232699669766534882843242401 : Int) = (17847445826973490123008434496122307490456350625 : Int) * 3361787046227898147380049 * 3361787046227898147380049 := rfl
  have hBridge15 : (q11EdgeS000G030082E2LogP1 * (q11EdgeS000G030082E2LogY ^ 2)) = N3.frac (17847445826973490123008434496122307490456350625) (11301612144185696195391232699669766534882843242401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11301612144185696195391232699669766534882843242401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11301612144185696195391232699669766534882843242401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17847445826973490123008434496122307490456350625 : Int) * 11301612144185696195391232699669766534882843242401 = (17847445826973490123008434496122307490456350625 : Int) * 11301612144185696195391232699669766534882843242401 := rfl
  have hBridge19 : (q11EdgeS000G030082E2LogP1 * (q11EdgeS000G030082E2LogY ^ 2)) = q11EdgeS000G030082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 1 q11EdgeS000G030082E2LogP1 q11EdgeS000G030082E2LogP2 q11EdgeS000G030082E2LogP1_exact hBridge19
theorem q11EdgeS000G030082E2LogP3_exact : (q11EdgeS000G030082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082E2LogP3 := by
  have hBridge1 : q11EdgeS000G030082E2LogP3 = N3.frac (2384317622160982475272173807417622427390073703942220454451445450640625) (37993613307815374158225514372341671140476239441451525676296349422378257649) := rfl
  have hBridge2 : q11EdgeS000G030082E2LogP2 = N3.frac (17847445826973490123008434496122307490456350625) (11301612144185696195391232699669766534882843242401) := rfl
  have hBridge3 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt4 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge8 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge10 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge9.trans hBridge8
  have hInt11 : (11301612144185696195391232699669766534882843242401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37993613307815374158225514372341671140476239441451525676296349422378257649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17847445826973490123008434496122307490456350625 : Int) * (133594333064593312947025 : Int) * (37993613307815374158225514372341671140476239441451525676296349422378257649 : Int) = (2384317622160982475272173807417622427390073703942220454451445450640625 : Int) * 11301612144185696195391232699669766534882843242401 * 3361787046227898147380049 := rfl
  have hBridge15 : (q11EdgeS000G030082E2LogP2 * (q11EdgeS000G030082E2LogY ^ 2)) = N3.frac (2384317622160982475272173807417622427390073703942220454451445450640625) (37993613307815374158225514372341671140476239441451525676296349422378257649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37993613307815374158225514372341671140476239441451525676296349422378257649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37993613307815374158225514372341671140476239441451525676296349422378257649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2384317622160982475272173807417622427390073703942220454451445450640625 : Int) * 37993613307815374158225514372341671140476239441451525676296349422378257649 = (2384317622160982475272173807417622427390073703942220454451445450640625 : Int) * 37993613307815374158225514372341671140476239441451525676296349422378257649 := rfl
  have hBridge19 : (q11EdgeS000G030082E2LogP2 * (q11EdgeS000G030082E2LogY ^ 2)) = q11EdgeS000G030082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 2 q11EdgeS000G030082E2LogP2 q11EdgeS000G030082E2LogP3 q11EdgeS000G030082E2LogP2_exact hBridge19
theorem q11EdgeS000G030082E2LogP4_exact : (q11EdgeS000G030082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082E2LogP4 := by
  have hBridge1 : q11EdgeS000G030082E2LogP4 = N3.frac (318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625) (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801) := rfl
  have hBridge2 : q11EdgeS000G030082E2LogP3 = N3.frac (2384317622160982475272173807417622427390073703942220454451445450640625) (37993613307815374158225514372341671140476239441451525676296349422378257649) := rfl
  have hBridge3 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt4 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge8 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge10 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge9.trans hBridge8
  have hInt11 : (37993613307815374158225514372341671140476239441451525676296349422378257649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2384317622160982475272173807417622427390073703942220454451445450640625 : Int) * (133594333064593312947025 : Int) * (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 : Int) = (318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625 : Int) * 37993613307815374158225514372341671140476239441451525676296349422378257649 * 3361787046227898147380049 := rfl
  have hBridge15 : (q11EdgeS000G030082E2LogP3 * (q11EdgeS000G030082E2LogY ^ 2)) = N3.frac (318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625) (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625 : Int) * 127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 = (318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625 : Int) * 127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 := rfl
  have hBridge19 : (q11EdgeS000G030082E2LogP3 * (q11EdgeS000G030082E2LogY ^ 2)) = q11EdgeS000G030082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 3 q11EdgeS000G030082E2LogP3 q11EdgeS000G030082E2LogP4 q11EdgeS000G030082E2LogP3_exact hBridge19
theorem q11EdgeS000G030082E2LogP5_exact : (q11EdgeS000G030082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082E2LogP5 := by
  have hBridge1 : q11EdgeS000G030082E2LogP5 = N3.frac (42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625) (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249) := rfl
  have hBridge2 : q11EdgeS000G030082E2LogP4 = N3.frac (318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625) (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801) := rfl
  have hBridge3 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt4 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge8 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge10 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge9.trans hBridge8
  have hInt11 : (127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318531322546753446742025904640819956938402627019278667912217761127264050299215618392937890625 : Int) * (133594333064593312947025 : Int) * (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 : Int) = (42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625 : Int) * 127726437057605609489890787696418255393083051440558005897011428760675879814433891406921110844244801 * 3361787046227898147380049 := rfl
  have hBridge15 : (q11EdgeS000G030082E2LogP4 * (q11EdgeS000G030082E2LogY ^ 2)) = N3.frac (42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625) (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625 : Int) * 429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 = (42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625 : Int) * 429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 := rfl
  have hBridge19 : (q11EdgeS000G030082E2LogP4 * (q11EdgeS000G030082E2LogY ^ 2)) = q11EdgeS000G030082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 4 q11EdgeS000G030082E2LogP4 q11EdgeS000G030082E2LogP5 q11EdgeS000G030082E2LogP4_exact hBridge19
theorem q11EdgeS000G030082E2LogP6_exact : (q11EdgeS000G030082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082E2LogP6 := by
  have hBridge1 : q11EdgeS000G030082E2LogP6 = N3.frac (5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625) (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201) := rfl
  have hBridge2 : q11EdgeS000G030082E2LogP5 = N3.frac (42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625) (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249) := rfl
  have hBridge3 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hInt4 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge8 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge10 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge9.trans hBridge8
  have hInt11 : (429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42553979595816381433644179506534192391688434798909637169127879212880819850605024701295234437216474899334505869140625 : Int) * (133594333064593312947025 : Int) * (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 : Int) = (5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625 : Int) * 429389081561101512136932273369412751607793863249311988820459302128468614000350575921528400333344625786541803017528139375249 * 3361787046227898147380049 := rfl
  have hBridge15 : (q11EdgeS000G030082E2LogP5 * (q11EdgeS000G030082E2LogY ^ 2)) = N3.frac (5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625) (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625 : Int) * 1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 = (5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625 : Int) * 1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 := rfl
  have hBridge19 : (q11EdgeS000G030082E2LogP5 * (q11EdgeS000G030082E2LogY ^ 2)) = q11EdgeS000G030082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2LogY ^ 2) 5 q11EdgeS000G030082E2LogP5 q11EdgeS000G030082E2LogP6 q11EdgeS000G030082E2LogP5_exact hBridge19
def q11EdgeS000G030082E2LogPositive : QI := ⟨((-1968563955445 : Rat) / 1099511627776), ((-1968563951847 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082E2LogPositive_exact : logPos q11EdgeS000G030082E2LogArgument q11EdgeS000G030082E2LogK = q11EdgeS000G030082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082E2LogArgument q11EdgeS000G030082E2LogK q11EdgeS000G030082E2LogDown q11EdgeS000G030082E2LogUp q11EdgeS000G030082E2LogY q11EdgeS000G030082E2LogH0 q11EdgeS000G030082E2LogP6 q11EdgeS000G030082E2LogPositive
    q11EdgeS000G030082E2LogDown_exact q11EdgeS000G030082E2LogUp_exact q11EdgeS000G030082E2LogY_exact q11EdgeS000G030082E2LogH0_exact q11EdgeS000G030082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E2LogDown = N3.frac (734006042231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082E2LogUp = N3.frac (91750755279) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G030082E2LogY = N3.frac (-365505585545) (1833517670007) := rfl
  have hBridge7 : q11EdgeS000G030082E2LogH0 = N3.frac (11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716) (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391) := rfl
  have hBridge8 : q11EdgeS000G030082E2LogP6 = N3.frac (5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625) (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734006042231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734006042230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833517670007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833517670006 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365505585545 : Int) * 1 < (0 : Int) * 1833517670007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365505585544 rfl
  have hBridge16 : q11EdgeS000G030082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082E2LogY) = N3.frac (365505585545) (1833517670007) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365505585545) (1833517670007))
  have hInt18 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365505585545 : Int) * (11170557204108476635802403891116522086363660385849980391995671582722735337723826027942978931448041660873145143124399964665716 : Int) * (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 : Int) = (-4082901051751586832466909345141130829000274749139617715703146572948590284998810359841010046210514882000993231503456639861919836766675220 : Int) * 1833517670007 * 11020986426734938811514595016481593957933375823399007713058455421297361092675664781985895608555845395187906277449888910631391 := rfl
  have hBridge22 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0) = N3.frac (-4082901051751586832466909345141130829000274749139617715703146572948590284998810359841010046210514882000993231503456639861919836766675220) (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4082901051751586832466909345141130829000274749139617715703146572948590284998810359841010046210514882000993231503456639861919836766675220 : Int) * (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 : Int) = (-8165802103503173664933818690282261658000549498279235431406293145897180569997620719682020092421029764001986463006913279723839673533350440 : Int) * 1 * 20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) = N3.frac (-8165802103503173664933818690282261658000549498279235431406293145897180569997620719682020092421029764001986463006913279723839673533350440) (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2646709621693016069498854799436558975480427905224609953536607908963955734686223432833281727872609203807394186210610480053388940316154923170752905286485930720407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365505585545 : Int) * (5684970523347401589275161867890098985307739415774222930378014634059051146423992948422443249036258740648223023090241551591616983222900390625 : Int) * (2646709621693016069498854799436558975480427905224609953536607908963955734686223432833281727872609203807394186210610480053388940316154923170752905286485930720407 : Int) = (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625 : Int) * 1833517670007 * 1443514652183805497185946487745742504933812668241191951457396952876791177047170695984594210646858420695158164069258396023477718403439536605027007201 := rfl
  have hBridge32 : ((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) = N3.frac (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625) (2646709621693016069498854799436558975480427905224609953536607908963955734686223432833281727872609203807394186210610480053388940316154923170752905286485930720407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833517670007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365505585545 : Int) * (-365505585545 : Int) * (3361787046227898147380049 : Int) = (133594333064593312947025 : Int) * 1833517670007 * 1833517670007 := rfl
  have hBridge37 : (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) = N3.frac (133594333064593312947025) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082E2LogY ^ 2) = (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogY) := pow_two q11EdgeS000G030082E2LogY
  have hBridge39 : (q11EdgeS000G030082E2LogY ^ 2) = N3.frac (133594333064593312947025) (3361787046227898147380049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3361787046227898147380049 - (133594333064593312947025 : Int) * 1) * (3361787046227898147380049 : Int) = (3228192713163304834433024 : Int) * 1 * 3361787046227898147380049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2)) = N3.frac (3228192713163304834433024) (3361787046227898147380049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2646709621693016069498854799436558975480427905224609953536607908963955734686223432833281727872609203807394186210610480053388940316154923170752905286485930720407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3361787046227898147380049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2541531809456972749673765746394204120707814056661324974829979968967963082588198683795264674821874601782334624515853304176568502905270808363876254459097442680832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3228192713163304834433024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625 : Int) * 3361787046227898147380049 * (2541531809456972749673765746394204120707814056661324974829979968967963082588198683795264674821874601782334624515853304176568502905270808363876254459097442680832 : Int) = (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625 : Int) * 2646709621693016069498854799436558975480427905224609953536607908963955734686223432833281727872609203807394186210610480053388940316154923170752905286485930720407 * (3228192713163304834433024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))) = N3.frac (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625) (2541531809456972749673765746394204120707814056661324974829979968967963082588198683795264674821874601782334624515853304176568502905270808363876254459097442680832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2541531809456972749673765746394204120707814056661324974829979968967963082588198683795264674821874601782334624515853304176568502905270808363876254459097442680832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625 : Int) * (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) = (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625 : Int) * 1 * 2541531809456972749673765746394204120707814056661324974829979968967963082588198683795264674821874601782334624515853304176568502905270808363876254459097442680832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2)))) = N3.frac (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625) (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G030082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G030082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G030082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G030082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((91750755279 : Int) * 1099511627776 - (734006042231 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G030082E2LogUp - q11EdgeS000G030082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734006042231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734006042231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734006042231 : Int) = (1 : Int) * 1099511627776 * (734006042231 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082E2LogUp - q11EdgeS000G030082E2LogDown) / q11EdgeS000G030082E2LogDown) = N3.frac (1) (734006042231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8165802103503173664933818690282261658000549498279235431406293145897180569997620719682020092421029764001986463006913279723839673533350440 : Int) * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 - (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625 : Int) * 20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737) * (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) = (-513521745863522219384461306286274127131013889919005863523025327587312816669063451170593007085909818380693457474872966173534842780284532542579745759641395741545 : Int) * 20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) = N3.frac (-513521745863522219384461306286274127131013889919005863523025327587312816669063451170593007085909818380693457474872966173534842780284532542579745759641395741545) (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-513521745863522219384461306286274127131013889919005863523025327587312816669063451170593007085909818380693457474872966173534842780284532542579745759641395741545 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416) * (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 : Int) = (-1084889103837985528755069722296563578207954002108455204018417510795101229369968698755284506828932295716324522115802977022242474317236481934111537999782984312981396017404076413 : Int) * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) + ((q11EdgeS000G030082E2LogK : Rat) * L2.hi)) = N3.frac (-1084889103837985528755069722296563578207954002108455204018417510795101229369968698755284506828932295716324522115802977022242474317236481934111537999782984312981396017404076413) (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16503453308162160712167310041520805978622169199099512823571298499791968068754536907761458927414770141443731328025021455692003265618641612752443210773360017408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8165802103503173664933818690282261658000549498279235431406293145897180569997620719682020092421029764001986463006913279723839673533350440 : Int) * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 + (2077888479942157111342281630647826563332915647182833561685182007016332389380805075450096103758530007936753048918348793689983292166252648528599853515625 : Int) * 20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737) * (16503453308162160712167310041520805978622169199099512823571298499791968068754536907761458927414770141443731328025021455692003265618641612752443210773360017408 : Int) = (-6669113528672016357144767319502738517342347574716552846199457197622711722550632109207569560853475465761473267550219069309574745458674652078888944187554398835 : Int) * 20207173354325817622267953997293545916751452412658413733122760811847415075740420484416566942536446983125050047774609201121855477553389737 * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) = N3.frac (-6669113528672016357144767319502738517342347574716552846199457197622711722550632109207569560853475465761473267550219069309574745458674652078888944187554398835) (16503453308162160712167310041520805978622169199099512823571298499791968068754536907761458927414770141443731328025021455692003265618641612752443210773360017408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16503453308162160712167310041520805978622169199099512823571298499791968068754536907761458927414770141443731328025021455692003265618641612752443210773360017408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734006042231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6669113528672016357144767319502738517342347574716552846199457197622711722550632109207569560853475465761473267550219069309574745458674652078888944187554398835 : Int) * 734006042231 + (1 : Int) * 16503453308162160712167310041520805978622169199099512823571298499791968068754536907761458927414770141443731328025021455692003265618641612752443210773360017408) * (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) = (-513521741706013985053323712660548116951900609026985499991520210324650006824356896724645302519074009256310071190201412634391271468181239772558540958570878123159 : Int) * 16503453308162160712167310041520805978622169199099512823571298499791968068754536907761458927414770141443731328025021455692003265618641612752443210773360017408 * 734006042231 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) + ((q11EdgeS000G030082E2LogUp - q11EdgeS000G030082E2LogDown) / q11EdgeS000G030082E2LogDown)) = N3.frac (-513521741706013985053323712660548116951900609026985499991520210324650006824356896724645302519074009256310071190201412634391271468181239772558540958570878123159) (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-513521741706013985053323712660548116951900609026985499991520210324650006824356896724645302519074009256310071190201412634391271468181239772558540958570878123159 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416) * (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 : Int) = (-1084889101855531117089306284341096839064207126994770279104909605159589766767574339922488568504278666504813553449967869151699039250718105548328450601265476556390611823192546947 : Int) * 1270765904728486374836882873197102060353907028330662487414989984483981541294099341897632337410937300891167312257926652088284251452635404181938127229548721340416 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) + ((q11EdgeS000G030082E2LogUp - q11EdgeS000G030082E2LogDown) / q11EdgeS000G030082E2LogDown)) + ((q11EdgeS000G030082E2LogK : Rat) * L2.lo)) = N3.frac (-1084889101855531117089306284341096839064207126994770279104909605159589766767574339922488568504278666504813553449967869151699039250718105548328450601265476556390611823192546947) (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1968563955445 : Int) * 605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 ≤ (-1084889103837985528755069722296563578207954002108455204018417510795101229369968698755284506828932295716324522115802977022242474317236481934111537999782984312981396017404076413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11885935191906791439325577600319504033642331422027287062530667507248881791907874677211421373067366461412075060095149322014817813758897372128632075682777299160317204482752512 rfl
  have hInt115 : (-1084889103837985528755069722296563578207954002108455204018417510795101229369968698755284506828932295716324522115802977022242474317236481934111537999782984312981396017404076413 : Int) * 1099511627776 < ((-1968563955445 : Int)+1) * 605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594062467560247737577590160122602849879620526172778662823309741048726813481538848258289838149817622748319652662991518734608760950505878944484625918753830700839682795517247487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) + ((q11EdgeS000G030082E2LogK : Rat) * L2.hi))) = N3.frac (-1968563955445) 1099511627776 := root129_rdn_cert (-1968563955445 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1968563951847 : Int)-1) * 605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 < (-1084889101855531117089306284341096839064207126994770279104909605159589766767574339922488568504278666504813553449967869151699039250718105548328450601265476556390611823192546947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147158398028027233754632742016515585988240408148438883240393087927843538531351036260395123290129733307277908267111521345180859702360656509097788771042922997011597232730800127 rfl
  have hInt119 : (-1084889101855531117089306284341096839064207126994770279104909605159589766767574339922488568504278666504813553449967869151699039250718105548328450601265476556390611823192546947 : Int) * 1099511627776 ≤ (-1968563951847 : Int) * 605948402752154529016915737722922353913262857594805949885840408555975695273446722935501259522884989209731727723086668056623578764264776316613257994436608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458790004724127295262282995706406767925022449446367066645447320628132156742095686675106136232755255902453819455975146711442719061904119807515469223393685002988402767269199872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) + ((q11EdgeS000G030082E2LogUp - q11EdgeS000G030082E2LogDown) / q11EdgeS000G030082E2LogDown)) + ((q11EdgeS000G030082E2LogK : Rat) * L2.lo))) = N3.frac (-1968563951847) 1099511627776 := root129_rup_cert (-1968563951847 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082E2LogPositive.lo = N3.frac (-1968563955445) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G030082E2LogPositive.hi = N3.frac (-1968563951847) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1968563955445 : Int) * 1099511627776 = (-1968563955445 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) + ((q11EdgeS000G030082E2LogK : Rat) * L2.hi))) = q11EdgeS000G030082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1968563951847 : Int) * 1099511627776 = (-1968563951847 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082E2LogY * q11EdgeS000G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082E2LogY) * q11EdgeS000G030082E2LogP6) / ((1 : Rat) - (q11EdgeS000G030082E2LogY ^ 2))))) + ((q11EdgeS000G030082E2LogUp - q11EdgeS000G030082E2LogDown) / q11EdgeS000G030082E2LogDown)) + ((q11EdgeS000G030082E2LogK : Rat) * L2.lo))) = q11EdgeS000G030082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082E2LogValue : QI := ⟨((-1968563955445 : Rat) / 1099511627776), ((-1968563951847 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082E2LogValue_exact : logI q11EdgeS000G030082E2LogArgument = q11EdgeS000G030082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082E2LogArgument q11EdgeS000G030082E2LogK q11EdgeS000G030082E2LogPositive q11EdgeS000G030082E2LogValue q11EdgeS000G030082E2LogK_exact q11EdgeS000G030082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E2LogArgument = N3.frac (10692891569325762255753649976526300401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (10692891569325762255753649976526300401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10692891569325762255753649976526300400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082E2LogPositive.lo = N3.frac (-1968563955445) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G030082E2LogPositive.hi = N3.frac (-1968563951847) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082E2LogValue.lo = N3.frac (-1968563955445) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G030082E2LogValue.hi = N3.frac (-1968563951847) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1968563955445 : Int) * 1099511627776 = (-1968563955445 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G030082E2LogPositive.lo = q11EdgeS000G030082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1968563951847 : Int) * 1099511627776 = (-1968563951847 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082E2LogPositive.hi = q11EdgeS000G030082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082E2AtanMagnitude : Rat := ((3241783124507401049 : Rat) / 428641742000000000)
def q11EdgeS000G030082E2AtanReduced : Rat := ((428641742000000000 : Rat) / 3241783124507401049)
def q11EdgeS000G030082E2AtanRatio : Rat := ((-1527216156507401049 : Rat) / 13395774240029604196)
def q11EdgeS000G030082E2AtanDown : Rat := ((-125352360537 : Rat) / 1099511627776)
def q11EdgeS000G030082E2AtanUp : Rat := ((-15669045067 : Rat) / 137438953472)
def q11EdgeS000G030082E2AtanIndex : Nat := 1
theorem q11EdgeS000G030082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082E2AtanArgument = q11EdgeS000G030082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082E2AtanArgument = N3.frac (3241783124507401049) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (3241783124507401049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3241783124507401049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082E2AtanMagnitude = N3.frac (3241783124507401049) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3241783124507401049 : Int) * 428641742000000000 = (3241783124507401049 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082E2AtanArgument = q11EdgeS000G030082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082E2AtanMagnitude = q11EdgeS000G030082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G030082E2AtanMagnitude = N3.frac (3241783124507401049) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (3241783124507401049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2813141382507401048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (3241783124507401049 : Int) = (428641742000000000 : Int) * 1 * (3241783124507401049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082E2AtanMagnitude) = N3.frac (428641742000000000) (3241783124507401049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082E2AtanReduced = N3.frac (428641742000000000) (3241783124507401049) := rfl
  have hInt14 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 3241783124507401049 = (428641742000000000 : Int) * 3241783124507401049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082E2AtanMagnitude) = q11EdgeS000G030082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082E2AtanIndex_exact : atIdx q11EdgeS000G030082E2AtanReduced = q11EdgeS000G030082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G030082E2AtanReduced = N3.frac (428641742000000000) (3241783124507401049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3241783124507401049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3241783124507401048 rfl
  have hInt12 : (1 : Int) * 3241783124507401049 ≤ (428641742000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187350811492598951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G030082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3241783124507401049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3241783124507401048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (428641742000000000 : Int) * 8 < (3 : Int) * 3241783124507401049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6296215437522203146 rfl
  have hBridge25 : q11EdgeS000G030082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G030082E2AtanIndex]
theorem q11EdgeS000G030082E2AtanRatio_exact : (q11EdgeS000G030082E2AtanReduced - (q11EdgeS000G030082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082E2AtanReduced * ((q11EdgeS000G030082E2AtanIndex : Rat) / 4)) = q11EdgeS000G030082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G030082E2AtanReduced = N3.frac (428641742000000000) (3241783124507401049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G030082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G030082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G030082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12967132498029604196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 4 - (1 : Int) * 3241783124507401049) * (12967132498029604196 : Int) = (-1527216156507401049 : Int) * 3241783124507401049 * 4 := rfl
  have hBridge16 : (q11EdgeS000G030082E2AtanReduced - ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1527216156507401049) (12967132498029604196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (1 : Int) * (3241783124507401049 : Int) = (107160435500000000 : Int) * 3241783124507401049 * 4 := rfl
  have hBridge22 : (q11EdgeS000G030082E2AtanReduced * ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (107160435500000000) (3241783124507401049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3241783124507401049 + (107160435500000000 : Int) * 1) * (3241783124507401049 : Int) = (3348943560007401049 : Int) * 1 * 3241783124507401049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082E2AtanReduced * ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3348943560007401049) (3241783124507401049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12967132498029604196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3241783124507401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13395774240029604196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3348943560007401049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1527216156507401049 : Int) * 3241783124507401049 * (13395774240029604196 : Int) = (-1527216156507401049 : Int) * 12967132498029604196 * (3348943560007401049 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082E2AtanReduced - ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082E2AtanReduced * ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1527216156507401049) (13395774240029604196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082E2AtanRatio = N3.frac (-1527216156507401049) (13395774240029604196) := rfl
  have hInt35 : (13395774240029604196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13395774240029604196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1527216156507401049 : Int) * 13395774240029604196 = (-1527216156507401049 : Int) * 13395774240029604196 := rfl
  have hBridge38 : ((q11EdgeS000G030082E2AtanReduced - ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082E2AtanReduced * ((q11EdgeS000G030082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082E2AtanDown_exact : rdn q11EdgeS000G030082E2AtanRatio = q11EdgeS000G030082E2AtanDown := by
  have hBridge1 : q11EdgeS000G030082E2AtanRatio = N3.frac (-1527216156507401049) (13395774240029604196) := rfl
  have hInt2 : 0 < (13395774240029604196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-125352360537 : Int) * 13395774240029604196 ≤ (-1527216156507401049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1189220353160076228 rfl
  have hInt4 : (-1527216156507401049 : Int) * 1099511627776 < ((-125352360537 : Int)+1) * 13395774240029604196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12206553886869527967 rfl
  have hBridge5 : (rdn q11EdgeS000G030082E2AtanRatio) = N3.frac (-125352360537) 1099511627776 := root129_rdn_cert (-125352360537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125352360537 : Int) * 1099511627776 = (-125352360537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082E2AtanRatio) = q11EdgeS000G030082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082E2AtanUp_exact : rup q11EdgeS000G030082E2AtanRatio = q11EdgeS000G030082E2AtanUp := by
  have hBridge1 : q11EdgeS000G030082E2AtanRatio = N3.frac (-1527216156507401049) (13395774240029604196) := rfl
  have hInt2 : 0 < (13395774240029604196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-125352360536 : Int)-1) * 13395774240029604196 < (-1527216156507401049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189220353160076227 rfl
  have hInt4 : (-1527216156507401049 : Int) * 1099511627776 ≤ (-125352360536 : Int) * 13395774240029604196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12206553886869527968 rfl
  have hBridge5 : (rup q11EdgeS000G030082E2AtanRatio) = N3.frac (-125352360536) 1099511627776 := root129_rup_cert (-125352360536 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082E2AtanUp = N3.frac (-15669045067) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125352360536 : Int) * 137438953472 = (-15669045067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082E2AtanRatio) = q11EdgeS000G030082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082E2AtanH0 : Rat := ((989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G030082E2AtanH1 : Rat := ((816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G030082E2AtanH2 : Rat := ((134796788073461675319706494628634124007743915519117686956034469706434216557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G030082E2AtanH3 : Rat := ((15915724067923997886870445762139285034729961992231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G030082E2AtanH4 : Rat := ((13156765087131138607412615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G030082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082E2AtanP1 : Rat := ((15713214292198034928369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G030082E2AtanP2 : Rat := ((246905103392536591797565151932350114961000161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G030082E2AtanP3 : Rat := ((3879672799444239494830752238990397451364564309389631594112232467409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G030082E2AtanP4 : Rat := ((60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G030082E2AtanP5 : Rat := ((957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G030082E2AtanP6 : Rat := ((15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G030082E2AtanH6_exact : hsum (-q11EdgeS000G030082E2AtanDown ^ 2) 6 0 = q11EdgeS000G030082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge8 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (-15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082E2AtanH5_exact : hsum (-q11EdgeS000G030082E2AtanDown ^ 2) 5 1 = q11EdgeS000G030082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge8 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (-15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15713214292198034928369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH6)) = q11EdgeS000G030082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E2AtanDown ^ 2) 5 0 q11EdgeS000G030082E2AtanH6 q11EdgeS000G030082E2AtanH5 q11EdgeS000G030082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1ca3661a5eebb57 : q11EdgeS000G030082E2AtanH4 = N3.frac (13156765087131138607412615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanH4_exact : hsum (-q11EdgeS000G030082E2AtanDown ^ 2) 4 2 = q11EdgeS000G030082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge8 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (-15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E2AtanH4 = N3.frac (13156765087131138607412615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1ca3661a5eebb57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15713214292198034928369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15713214292198034928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH5) = N3.frac (-15713214292198034928369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15713214292198034928369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13156765087131138607412615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH5)) = N3.frac (13156765087131138607412615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13156765087131138607412615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13156765087131138607412615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH5)) = q11EdgeS000G030082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E2AtanDown ^ 2) 4 1 q11EdgeS000G030082E2AtanH5 q11EdgeS000G030082E2AtanH4 q11EdgeS000G030082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58ae8c3c4d962e3a : q11EdgeS000G030082E2AtanH3 = N3.frac (15915724067923997886870445762139285034729961992231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanH3_exact : hsum (-q11EdgeS000G030082E2AtanDown ^ 2) 3 3 = q11EdgeS000G030082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge8 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (-15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E2AtanH3 = N3.frac (15915724067923997886870445762139285034729961992231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58ae8c3c4d962e3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E2AtanH4 = N3.frac (13156765087131138607412615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1ca3661a5eebb57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15713214292198034928369 : Int) * (13156765087131138607412615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22970563245133459052869628248546883069327997215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH4) = N3.frac (-22970563245133459052869628248546883069327997215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22970563245133459052869628248546883069327997215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15915724067923997886870445762139285034729961992231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH4)) = N3.frac (15915724067923997886870445762139285034729961992231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15915724067923997886870445762139285034729961992231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15915724067923997886870445762139285034729961992231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH4)) = q11EdgeS000G030082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E2AtanDown ^ 2) 3 2 q11EdgeS000G030082E2AtanH4 q11EdgeS000G030082E2AtanH3 q11EdgeS000G030082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c16573d9f62f7af3 : q11EdgeS000G030082E2AtanH2 = N3.frac (134796788073461675319706494628634124007743915519117686956034469706434216557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanH2_exact : hsum (-q11EdgeS000G030082E2AtanDown ^ 2) 2 4 = q11EdgeS000G030082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge8 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (-15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E2AtanH2 = N3.frac (134796788073461675319706494628634124007743915519117686956034469706434216557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c16573d9f62f7af3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E2AtanH3 = N3.frac (15915724067923997886870445762139285034729961992231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58ae8c3c4d962e3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15713214292198034928369 : Int) * (15915724067923997886870445762139285034729961992231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-250087182894783611641482585714120342194468908060994563865841558619501239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH3) = N3.frac (-250087182894783611641482585714120342194468908060994563865841558619501239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-250087182894783611641482585714120342194468908060994563865841558619501239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134796788073461675319706494628634124007743915519117686956034469706434216557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH3)) = N3.frac (134796788073461675319706494628634124007743915519117686956034469706434216557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134796788073461675319706494628634124007743915519117686956034469706434216557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134796788073461675319706494628634124007743915519117686956034469706434216557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH3)) = q11EdgeS000G030082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E2AtanDown ^ 2) 2 3 q11EdgeS000G030082E2AtanH3 q11EdgeS000G030082E2AtanH2 q11EdgeS000G030082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_87b527ea929b252f : q11EdgeS000G030082E2AtanH1 = N3.frac (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanH1_exact : hsum (-q11EdgeS000G030082E2AtanDown ^ 2) 1 5 = q11EdgeS000G030082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge8 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (-15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E2AtanH1 = N3.frac (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87b527ea929b252f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E2AtanH2 = N3.frac (134796788073461675319706494628634124007743915519117686956034469706434216557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c16573d9f62f7af3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15713214292198034928369 : Int) * (134796788073461675319706494628634124007743915519117686956034469706434216557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2118090816898307614818375017025679760635267654015223267418666863622202427821884033178276128805533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH2) = N3.frac (-2118090816898307614818375017025679760635267654015223267418666863622202427821884033178276128805533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2118090816898307614818375017025679760635267654015223267418666863622202427821884033178276128805533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH2)) = N3.frac (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH2)) = q11EdgeS000G030082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E2AtanDown ^ 2) 1 4 q11EdgeS000G030082E2AtanH2 q11EdgeS000G030082E2AtanH1 q11EdgeS000G030082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e26a928f8adb40c0 : q11EdgeS000G030082E2AtanH0 = N3.frac (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanH0_exact : hsum (-q11EdgeS000G030082E2AtanDown ^ 2) 0 6 = q11EdgeS000G030082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge8 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (-15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082E2AtanH0 = N3.frac (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e26a928f8adb40c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082E2AtanH1 = N3.frac (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87b527ea929b252f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15713214292198034928369 : Int) * (816000736378855458877628231824200524840135438145265646627355018420687987142080959659305575084165161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4273998144437450856805334701535917550139278286339092852463644195384067488514177463660352203026504156306585336934933450803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH1) = N3.frac (-4273998144437450856805334701535917550139278286339092852463644195384067488514177463660352203026504156306585336934933450803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4273998144437450856805334701535917550139278286339092852463644195384067488514177463660352203026504156306585336934933450803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH1)) = N3.frac (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082E2AtanDown ^ 2)) * q11EdgeS000G030082E2AtanH1)) = q11EdgeS000G030082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082E2AtanDown ^ 2) 0 5 q11EdgeS000G030082E2AtanH1 q11EdgeS000G030082E2AtanH0 q11EdgeS000G030082E2AtanH1_exact hBridge33
theorem q11EdgeS000G030082E2AtanP0_exact : (q11EdgeS000G030082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07add91a881eddc6 : q11EdgeS000G030082E2AtanP1 = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanP1_exact : (q11EdgeS000G030082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G030082E2AtanP1 = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07add91a881eddc6
  have hBridge2 : q11EdgeS000G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge10 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15713214292198034928369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E2AtanP0 * (q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15713214292198034928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15713214292198034928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E2AtanP0 * (q11EdgeS000G030082E2AtanDown ^ 2)) = q11EdgeS000G030082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2AtanDown ^ 2) 0 q11EdgeS000G030082E2AtanP0 q11EdgeS000G030082E2AtanP1 q11EdgeS000G030082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_309ea8983ca3ce82 : q11EdgeS000G030082E2AtanP2 = N3.frac (246905103392536591797565151932350114961000161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanP2_exact : (q11EdgeS000G030082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G030082E2AtanP2 = N3.frac (246905103392536591797565151932350114961000161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_309ea8983ca3ce82
  have hBridge2 : q11EdgeS000G030082E2AtanP1 = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07add91a881eddc6
  have hBridge3 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge10 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15713214292198034928369 : Int) * (15713214292198034928369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (246905103392536591797565151932350114961000161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E2AtanP1 * (q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (246905103392536591797565151932350114961000161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246905103392536591797565151932350114961000161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (246905103392536591797565151932350114961000161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E2AtanP1 * (q11EdgeS000G030082E2AtanDown ^ 2)) = q11EdgeS000G030082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2AtanDown ^ 2) 1 q11EdgeS000G030082E2AtanP1 q11EdgeS000G030082E2AtanP2 q11EdgeS000G030082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b83f4e4eeeedee1 : q11EdgeS000G030082E2AtanP3 = N3.frac (3879672799444239494830752238990397451364564309389631594112232467409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanP3_exact : (q11EdgeS000G030082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G030082E2AtanP3 = N3.frac (3879672799444239494830752238990397451364564309389631594112232467409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b83f4e4eeeedee1
  have hBridge2 : q11EdgeS000G030082E2AtanP2 = N3.frac (246905103392536591797565151932350114961000161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_309ea8983ca3ce82
  have hBridge3 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge10 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246905103392536591797565151932350114961000161 : Int) * (15713214292198034928369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3879672799444239494830752238990397451364564309389631594112232467409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E2AtanP2 * (q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (3879672799444239494830752238990397451364564309389631594112232467409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3879672799444239494830752238990397451364564309389631594112232467409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3879672799444239494830752238990397451364564309389631594112232467409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E2AtanP2 * (q11EdgeS000G030082E2AtanDown ^ 2)) = q11EdgeS000G030082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2AtanDown ^ 2) 2 q11EdgeS000G030082E2AtanP2 q11EdgeS000G030082E2AtanP3 q11EdgeS000G030082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bfe2b3421272cc20 : q11EdgeS000G030082E2AtanP4 = N3.frac (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanP4_exact : (q11EdgeS000G030082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G030082E2AtanP4 = N3.frac (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfe2b3421272cc20
  have hBridge2 : q11EdgeS000G030082E2AtanP3 = N3.frac (3879672799444239494830752238990397451364564309389631594112232467409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b83f4e4eeeedee1
  have hBridge3 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge10 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3879672799444239494830752238990397451364564309389631594112232467409 : Int) * (15713214292198034928369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E2AtanP3 * (q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E2AtanP3 * (q11EdgeS000G030082E2AtanDown ^ 2)) = q11EdgeS000G030082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2AtanDown ^ 2) 3 q11EdgeS000G030082E2AtanP3 q11EdgeS000G030082E2AtanP4 q11EdgeS000G030082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f44a99e3a6f84aec : q11EdgeS000G030082E2AtanP5 = N3.frac (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanP5_exact : (q11EdgeS000G030082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G030082E2AtanP5 = N3.frac (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f44a99e3a6f84aec
  have hBridge2 : q11EdgeS000G030082E2AtanP4 = N3.frac (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfe2b3421272cc20
  have hBridge3 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge10 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60962130081279184412178533874183401648968896536814090615533943905768838248258017442025921 : Int) * (15713214292198034928369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E2AtanP4 * (q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E2AtanP4 * (q11EdgeS000G030082E2AtanDown ^ 2)) = q11EdgeS000G030082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2AtanDown ^ 2) 4 q11EdgeS000G030082E2AtanP4 q11EdgeS000G030082E2AtanP5 q11EdgeS000G030082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75565204159547af : q11EdgeS000G030082E2AtanP6 = N3.frac (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanP6_exact : (q11EdgeS000G030082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G030082E2AtanP6 = N3.frac (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75565204159547af
  have hBridge2 : q11EdgeS000G030082E2AtanP5 = N3.frac (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f44a99e3a6f84aec
  have hBridge3 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125352360537 : Int) * (-125352360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15713214292198034928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082E2AtanDown ^ 2) = (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanDown) := pow_two q11EdgeS000G030082E2AtanDown
  have hBridge10 : (q11EdgeS000G030082E2AtanDown ^ 2) = N3.frac (15713214292198034928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (957911013675991833211415140760381273946767782129658784715367995197770350110831119741993107214824487875476252849 : Int) * (15713214292198034928369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082E2AtanP5 * (q11EdgeS000G030082E2AtanDown ^ 2)) = N3.frac (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082E2AtanP5 * (q11EdgeS000G030082E2AtanDown ^ 2)) = q11EdgeS000G030082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082E2AtanDown ^ 2) 5 q11EdgeS000G030082E2AtanP5 q11EdgeS000G030082E2AtanP6 q11EdgeS000G030082E2AtanP5_exact hBridge19
def q11EdgeS000G030082E2AtanSeries : QI := ⟨((-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137 : Rat) / (5005 * 2 ^ 520)), ((-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G030082E2AtanShifted : QI := ⟨((215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS000G030082E2AtanPositive : QI := ⟨((2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS000G030082E2AtanValue : QI := ⟨((791282699231 : Rat) / 549755813888), ((24727584351 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_c25c81e5b151475e : q11EdgeS000G030082E2AtanSeries.lo = N3.frac (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e05ac7b301c482d : q11EdgeS000G030082E2AtanSeries.hi = N3.frac (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanSeries_exact : atser q11EdgeS000G030082E2AtanRatio = q11EdgeS000G030082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082E2AtanRatio q11EdgeS000G030082E2AtanDown q11EdgeS000G030082E2AtanUp q11EdgeS000G030082E2AtanH0 q11EdgeS000G030082E2AtanP6 q11EdgeS000G030082E2AtanSeries
    q11EdgeS000G030082E2AtanDown_exact q11EdgeS000G030082E2AtanUp_exact q11EdgeS000G030082E2AtanH0_exact q11EdgeS000G030082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E2AtanDown = N3.frac (-125352360537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082E2AtanUp = N3.frac (-15669045067) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G030082E2AtanH0 = N3.frac (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e26a928f8adb40c0
  have hBridge7 : q11EdgeS000G030082E2AtanP6 = N3.frac (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75565204159547af
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-125352360537 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125352360536 rfl
  have hBridge11 : q11EdgeS000G030082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-125352360537 : Int) * (989892204919022356160723546519623654066797451952911959587340208072765266987969682468753108809826560946516135872572851498957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-124085324563775175279022241122113155830134560478154354705211443503213869678047039678448547932368970036206494637986831170895418743459909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanH0) = N3.frac (-124085324563775175279022241122113155830134560478154354705211443503213869678047039678448547932368970036206494637986831170895418743459909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G030082E2AtanDown) = N3.frac (125352360537) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-125352360537) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (125352360537 : Int) * (15051861030747502169870089869406266373783122919144073736725995509882511924877820922000959936862630123905093677124839566632712247173281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1886786310679081334609745323762405548613521628806335830492989807135035781318486467889586085465697167933828284985711958914826580665840579025211897 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G030082E2AtanDown) * q11EdgeS000G030082E2AtanP6) = N3.frac (1886786310679081334609745323762405548613521628806335830492989807135035781318486467889586085465697167933828284985711958914826580665840579025211897) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1886786310679081334609745323762405548613521628806335830492989807135035781318486467889586085465697167933828284985711958914826580665840579025211897 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1886786310679081334609745323762405548613521628806335830492989807135035781318486467889586085465697167933828284985711958914826580665840579025211897 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G030082E2AtanDown) * q11EdgeS000G030082E2AtanP6) / (13 : Rat)) = N3.frac (1886786310679081334609745323762405548613521628806335830492989807135035781318486467889586085465697167933828284985711958914826580665840579025211897) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-124085324563775175279022241122113155830134560478154354705211443503213869678047039678448547932368970036206494637986831170895418743459909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1886786310679081334609745323762405548613521628806335830492989807135035781318486467889586085465697167933828284985711958914826580665840579025211897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanH0) - (((-q11EdgeS000G030082E2AtanDown) * q11EdgeS000G030082E2AtanP6) / (13 : Rat))) = N3.frac (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-124085324563775175279022241122113155830134560478154354705211443503213869678047039678448547932368970036206494637986831170895418743459909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1886786310679081334609745323762405548613521628806335830492989807135035781318486467889586085465697167933828284985711958914826580665840579025211897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1950129385104592955036329884480923936006988782382892496399842856417543217701712944261047502008531225421604443090409064910546274874984272896816399342842532493447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanH0) + (((-q11EdgeS000G030082E2AtanDown) * q11EdgeS000G030082E2AtanP6) / (13 : Rat))) = N3.frac (-1950129385104592955036329884480923936006988782382892496399842856417543217701712944261047502008531225421604443090409064910546274874984272896816399342842532493447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15669045067 : Int) * 1099511627776 - (-125352360537 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS000G030082E2AtanUp - q11EdgeS000G030082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1950129385104592955036329884480923936006988782382892496399842856417543217701712944261047502008531225421604443090409064910546274874984272896816399342842532493447 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanH0) + (((-q11EdgeS000G030082E2AtanDown) * q11EdgeS000G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G030082E2AtanUp - q11EdgeS000G030082E2AtanDown)) = N3.frac (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G030082E2AtanSeries.lo = N3.frac (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c25c81e5b151475e
  have hBridge53 : q11EdgeS000G030082E2AtanSeries.hi = N3.frac (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e05ac7b301c482d
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanH0) - (((-q11EdgeS000G030082E2AtanDown) * q11EdgeS000G030082E2AtanP6) / (13 : Rat))) = q11EdgeS000G030082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G030082E2AtanDown * q11EdgeS000G030082E2AtanH0) + (((-q11EdgeS000G030082E2AtanDown) * q11EdgeS000G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G030082E2AtanUp - q11EdgeS000G030082E2AtanDown)) = q11EdgeS000G030082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_18198a82e9f59d2b : q11EdgeS000G030082E2AtanShifted.lo = N3.frac (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e312eee2fa08e136 : q11EdgeS000G030082E2AtanShifted.hi = N3.frac (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanShifted_exact : atanS q11EdgeS000G030082E2AtanReduced = q11EdgeS000G030082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082E2AtanReduced q11EdgeS000G030082E2AtanRatio q11EdgeS000G030082E2AtanIndex q11EdgeS000G030082E2AtanSeries q11EdgeS000G030082E2AtanShifted
    q11EdgeS000G030082E2AtanIndex_exact q11EdgeS000G030082E2AtanRatio_exact q11EdgeS000G030082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G030082E2AtanSeries.lo = N3.frac (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c25c81e5b151475e
  have hBridge9 : q11EdgeS000G030082E2AtanSeries.hi = N3.frac (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e05ac7b301c482d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1950129385106045780495552777108573439906285834655324908054023735007022819853206921812662736588806206707413029909718112689985273083348689363929096588691945654137 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G030082E2AtanSeries.lo) = N3.frac (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1950129385088968603541998343362859041871873985022620762695804675807493137118787958708254575079829093375771665774754131120283634727392555778541561474884550162567 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G030082E2AtanSeries.hi) = N3.frac (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G030082E2AtanShifted.lo = N3.frac (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18198a82e9f59d2b
  have hBridge21 : q11EdgeS000G030082E2AtanShifted.hi = N3.frac (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e312eee2fa08e136
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G030082E2AtanSeries.lo) = q11EdgeS000G030082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G030082E2AtanSeries.hi) = q11EdgeS000G030082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G030082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_647513ba8fbea1b1 : q11EdgeS000G030082E2AtanPositive.lo = N3.frac (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0783168b7167b50f : q11EdgeS000G030082E2AtanPositive.hi = N3.frac (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082E2AtanPositive_exact : atanP q11EdgeS000G030082E2AtanMagnitude = q11EdgeS000G030082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082E2AtanMagnitude q11EdgeS000G030082E2AtanReduced q11EdgeS000G030082E2AtanShifted q11EdgeS000G030082E2AtanPositive
    q11EdgeS000G030082E2AtanReduced_exact q11EdgeS000G030082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E2AtanMagnitude = N3.frac (3241783124507401049) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (3241783124507401049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2813141382507401048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082E2AtanShifted.lo = N3.frac (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18198a82e9f59d2b
  have hBridge24 : q11EdgeS000G030082E2AtanShifted.hi = N3.frac (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e312eee2fa08e136
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (215377552111875939985389975242936482379092935016807169894673612313653135360812222021558159682566219691844981257217056033724287135681896268882109321710631817893072115670455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082E2AtanShifted.hi) = N3.frac (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (215377552110247333476380352093573145848608138194058364046489734094358880456214152571405590375059431259483876755829024873621156185281496557286256406543206920331814466096458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082E2AtanShifted.lo) = N3.frac (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082E2AtanPositive.lo = N3.frac (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_647513ba8fbea1b1
  have hBridge46 : q11EdgeS000G030082E2AtanPositive.hi = N3.frac (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0783168b7167b50f
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082E2AtanShifted.hi) = q11EdgeS000G030082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082E2AtanShifted.lo) = q11EdgeS000G030082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082E2AtanValue_exact : atanI q11EdgeS000G030082E2AtanArgument = q11EdgeS000G030082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082E2AtanArgument q11EdgeS000G030082E2AtanMagnitude q11EdgeS000G030082E2AtanPositive q11EdgeS000G030082E2AtanValue
    q11EdgeS000G030082E2AtanMagnitude_exact q11EdgeS000G030082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E2AtanArgument = N3.frac (3241783124507401049) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (3241783124507401049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3241783124507401049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082E2AtanPositive.lo = N3.frac (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_647513ba8fbea1b1
  have hBridge10 : q11EdgeS000G030082E2AtanPositive.hi = N3.frac (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0783168b7167b50f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1582565398462 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1095848668440529070857065575683992416858708611031486994172347435134376559667926535537477789332503794428194484176999909288413709113641758971601390005524663830328577462766665728 rfl
  have hInt13 : (2358108334383734830011606538964330012835288488753406892092857757316637659548599072712731390061865708251119110520322176678523403470955003220796087564802139753605252299012434903 : Int) * 1099511627776 < ((1582565398462 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 542483330811489935084535867578220958825720733013066932964039894597738405432613079181598891876611236225824301228843906251699527787573880251589538052958024169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS000G030082E2AtanPositive.lo) = N3.frac (1582565398462) 1099511627776 := root129_rdn_cert (1582565398462 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1582565398464 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1248188471923095040195757017496300334562787413340910972133175704949669179100634528168165869937513502704560187034100936145438710106886249798320238612245474179257458715938258943 rfl
  have hInt17 : (2358108334385363436528807822109953444395481292792466764819463782256154684088879078811544534194875194757075598427755782991896628348384622010092506664475642847282464588878844969 : Int) * 1099511627776 ≤ (1582565398464 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 390143527328923965745844425765913041121641930703642955003211624782445785999905086550910811271601527949458598371742879394674526794329389424870689446237213820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS000G030082E2AtanPositive.hi) = N3.frac (1582565398464) 1099511627776 := root129_rup_cert (1582565398464 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082E2AtanValue.lo = N3.frac (791282699231) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G030082E2AtanValue.hi = N3.frac (24727584351) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582565398462 : Int) * 549755813888 = (791282699231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082E2AtanPositive.lo) = q11EdgeS000G030082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582565398464 : Int) * 17179869184 = (24727584351 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082E2AtanPositive.hi) = q11EdgeS000G030082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082E2 : EV := ⟨⟨((-759191056559 : Rat) / 1099511627776), ((-759191055829 : Rat) / 1099511627776)⟩, ⟨((-1968563955445 : Rat) / 2199023255552), ((-1968563951847 : Rat) / 2199023255552)⟩, ⟨((791282699231 : Rat) / 549755813888), ((24727584351 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS000G030082E2AtU_exact : edge q11EdgeS000G030082E2U q11EdgeS000G030082Y = q11EdgeS000G030082E2 := by
  refine q11Edge082_exact q11EdgeS000G030082E2U q11EdgeS000G030082Y q11EdgeS000G030082E2LogArgument q11EdgeS000G030082E2AtanArgument q11EdgeS000G030082E2LogValue q11EdgeS000G030082E2AtanValue q11EdgeS000G030082E2
    q11EdgeS000G030082E2LogArgument_exact q11EdgeS000G030082E2AtanArgument_exact q11EdgeS000G030082E2LogValue_exact q11EdgeS000G030082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082E2U = N3.frac (3241783124507401049) (8004379534691005000) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (8004379534691005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8004379534691004999 rfl
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (3241783124507401049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3241783124507401049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082E2LogValue.lo = N3.frac (-1968563955445) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G030082E2LogValue.hi = N3.frac (-1968563951847) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1968563955445 : Int) * (2199023255552 : Int) = (-1968563955445 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.lo) = N3.frac (-1968563955445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1968563951847 : Int) * (2199023255552 : Int) = (-1968563951847 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.hi) = N3.frac (-1968563951847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082E2AtanValue.lo = N3.frac (791282699231) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G030082E2AtanValue.hi = N3.frac (24727584351) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1968563955445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4167587210997 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4167587210997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3241783124507401049 : Int) * (-4167587210997 : Int) * (17601816743050016737470709760000 : Int) = (-13510413890522939937286862135853 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.lo) - (1 : Rat))) = N3.frac (-13510413890522939937286862135853) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (791282699231 : Int) * (6875709665253912788074496 : Int) = (529963741582559219378125 : Int) * 1600875906938201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.lo) = N3.frac (529963741582559219378125) (6875709665253912788074496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13510413890522939937286862135853 : Int) * 6875709665253912788074496 + (529963741582559219378125 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-12153706712071588335678862135853 : Int) * 17601816743050016737470709760000 * 6875709665253912788074496 := rfl
  have hBridge57 : ((q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.lo)) = N3.frac (-12153706712071588335678862135853) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1968563951847 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4167587207399 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4167587207399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3241783124507401049 : Int) * (-4167587207399 : Int) * (17601816743050016737470709760000 : Int) = (-13510413878859004255309233161551 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.hi) - (1 : Rat))) = N3.frac (-13510413878859004255309233161551) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (214865927039184774627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (24727584351 : Int) * (214865927039184774627328 : Int) = (16561366924475905378125 : Int) * 1600875906938201 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.hi) = N3.frac (16561366924475905378125) (214865927039184774627328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (214865927039184774627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13510413878859004255309233161551 : Int) * 214865927039184774627328 + (16561366924475905378125 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-12153706700405938086733233161551 : Int) * 17601816743050016737470709760000 * 214865927039184774627328 := rfl
  have hBridge77 : ((q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.hi)) = N3.frac (-12153706700405938086733233161551) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-759191056559 : Int) * 17601816743050016737470709760000 ≤ (-12153706712071588335678862135853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12109387098981863022809235587072 rfl
  have hInt80 : (-12153706712071588335678862135853 : Int) * 1099511627776 < ((-759191056559 : Int)+1) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5492429644068153714661474172927 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.lo))) = N3.frac (-759191056559) 1099511627776 := root129_rdn_cert (-759191056559 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-759191055829 : Int)-1) * 17601816743050016737470709760000 < (-12153706700405938086733233161551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6903075699227802661603113959423 rfl
  have hInt84 : (-12153706700405938086733233161551 : Int) * 1099511627776 ≤ (-759191055829 : Int) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10698741043822214075867595800576 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.hi))) = N3.frac (-759191055829) 1099511627776 := root129_rup_cert (-759191055829 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082E2.g.lo = N3.frac (-759191056559) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-759191056559 : Int) * 1099511627776 = (-759191056559 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.lo))) = q11EdgeS000G030082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082E2.g.hi = N3.frac (-759191055829) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-759191055829 : Int) * 1099511627776 = (-759191055829 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082E2AtanValue.hi))) = q11EdgeS000G030082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082E2.l.lo = N3.frac (-1968563955445) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1968563955445 : Int) * 2199023255552 = (-1968563955445 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.lo) = q11EdgeS000G030082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082E2.l.hi = N3.frac (-1968563951847) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1968563951847 : Int) * 2199023255552 = (-1968563951847 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082E2LogValue.hi) = q11EdgeS000G030082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082E2.a.lo = N3.frac (791282699231) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (791282699231 : Int) * 549755813888 = (791282699231 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G030082E2AtanValue.lo = q11EdgeS000G030082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082E2.a.hi = N3.frac (24727584351) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (24727584351 : Int) * 17179869184 = (24727584351 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS000G030082E2AtanValue.hi = q11EdgeS000G030082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082E2_exact : edge (q11EdgeS000G030082X - 2) q11EdgeS000G030082Y = q11EdgeS000G030082E2 := by
  rw [q11EdgeS000G030082E2U_exact]
  exact q11EdgeS000G030082E2AtU_exact

end Li2Lean.P0.Q11Data
end
