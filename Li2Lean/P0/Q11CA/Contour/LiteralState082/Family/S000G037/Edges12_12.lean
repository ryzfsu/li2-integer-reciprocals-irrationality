/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082F03U : Rat := ((7386465858669690939381 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082F03LogArgument : Rat := ((54566660118086860233828519262085006216663161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082F03AtanArgument : Rat := ((7386465858669690939381 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082F03U_exact : q11EdgeS000G037082X + frequencyEdge 3 = q11EdgeS000G037082F03U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 2 + (7 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (7386465858669690939381 : Int) * 1251034646447456845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G037082X + frequencyEdge 3) = N3.frac (7386465858669690939381) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082F03U = N3.frac (7386465858669690939381) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7386465858669690939381 : Int) * 1251034646447456845000 = (7386465858669690939381 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X + frequencyEdge 3) = q11EdgeS000G037082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082F03LogArgument_exact : q11EdgeS000G037082F03U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082F03LogArgument := by
  have hBridge1 : q11EdgeS000G037082F03U = N3.frac (7386465858669690939381) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7386465858669690939381 : Int) * (7386465858669690939381 : Int) * (1565087686611913347569921368137354025000000 : Int) = (54559877881292974682747894262085006216663161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082F03U * q11EdgeS000G037082F03U) = N3.frac (54559877881292974682747894262085006216663161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03U ^ 2) = (q11EdgeS000G037082F03U * q11EdgeS000G037082F03U) := pow_two q11EdgeS000G037082F03U
  have hBridge8 : (q11EdgeS000G037082F03U ^ 2) = N3.frac (54559877881292974682747894262085006216663161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54559877881292974682747894262085006216663161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (54566660118086860233828519262085006216663161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082F03U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (54566660118086860233828519262085006216663161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082F03LogArgument = N3.frac (54566660118086860233828519262085006216663161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54566660118086860233828519262085006216663161 : Int) * 1565087686611913347569921368137354025000000 = (54566660118086860233828519262085006216663161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082F03U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082F03AtanArgument_exact : q11EdgeS000G037082F03U / q11EdgeS000G037082Y = q11EdgeS000G037082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G037082F03U = N3.frac (7386465858669690939381) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7386465858669690939381 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (7386465858669690939381 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082F03U / q11EdgeS000G037082Y) = N3.frac (7386465858669690939381) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082F03AtanArgument = N3.frac (7386465858669690939381) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7386465858669690939381 : Int) * 82354336825000000000 = (7386465858669690939381 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082F03U / q11EdgeS000G037082Y) = q11EdgeS000G037082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082F03LogK : Int := 5
def q11EdgeS000G037082F03LogDown : Rat := ((1197949598167 : Rat) / 1099511627776)
def q11EdgeS000G037082F03LogUp : Rat := ((149743699771 : Rat) / 137438953472)
def q11EdgeS000G037082F03LogY : Rat := ((98437970391 : Rat) / 2297461225943)
theorem q11EdgeS000G037082F03LogK_exact : logRed q11EdgeS000G037082F03LogArgument = q11EdgeS000G037082F03LogK := by
  have hBridge1 : q11EdgeS000G037082F03LogArgument = N3.frac (54566660118086860233828519262085006216663161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-43704087122687894592844208584237512213559 : Int) * 54566660118086860233828519262085006216663161 + (1523739588647284562146573379232976542921272 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082F03LogArgument.num = (54566660118086860233828519262085006216663161 : Int) ∧ q11EdgeS000G037082F03LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (-43704087122687894592844208584237512213559) (1523739588647284562146573379232976542921272) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54566660118086860233828519262085006216663161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54566660118086860233828519262085006216663161 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54566660118086860233828519262085006216663161 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50082805971581227122237483780395328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54566660118086860233828519262085006216663161 : Int) * 1 * (50082805971581227122237483780395328800000000 : Int) = (54566660118086860233828519262085006216663161 : Int) * 1565087686611913347569921368137354025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082F03LogArgument / pow2z (5 : Int)) = N3.frac (54566660118086860233828519262085006216663161) (50082805971581227122237483780395328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50082805971581227122237483780395328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50082805971581227122237483780395328799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54566660118086860233828519262085006216663161 : Int) * 3 ≤ (4 : Int) * 50082805971581227122237483780395328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36631243532064327787464377335326296550010517 rfl
  have hBridge42 : (q11EdgeS000G037082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50082805971581227122237483780395328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50082805971581227122237483780395328799999999 rfl
  have hInt45 : (2 : Int) * 50082805971581227122237483780395328800000000 ≤ (54566660118086860233828519262085006216663161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63534368411098126457010590225464361049989483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G037082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54566660118086860233828519262085006216663161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G037082F03LogDown_exact : rdn (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK) = q11EdgeS000G037082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogArgument = N3.frac (54566660118086860233828519262085006216663161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50082805971581227122237483780395328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54566660118086860233828519262085006216663161 : Int) * 1 * (50082805971581227122237483780395328800000000 : Int) = (54566660118086860233828519262085006216663161 : Int) * 1565087686611913347569921368137354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK) = N3.frac (54566660118086860233828519262085006216663161) (50082805971581227122237483780395328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50082805971581227122237483780395328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197949598167 : Int) * 50082805971581227122237483780395328800000000 ≤ (54566660118086860233828519262085006216663161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5865021968643709637091336602549176603559936 rfl
  have hInt18 : (54566660118086860233828519262085006216663161 : Int) * 1099511627776 < ((1197949598167 : Int)+1) * 50082805971581227122237483780395328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44217784002937517485146147177846152196440063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK)) = N3.frac (1197949598167) 1099511627776 := root129_rdn_cert (1197949598167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F03LogDown = N3.frac (1197949598167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197949598167 : Int) * 1099511627776 = (1197949598167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK)) = q11EdgeS000G037082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F03LogUp_exact : rup (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK) = q11EdgeS000G037082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogArgument = N3.frac (54566660118086860233828519262085006216663161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50082805971581227122237483780395328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54566660118086860233828519262085006216663161 : Int) * 1 * (50082805971581227122237483780395328800000000 : Int) = (54566660118086860233828519262085006216663161 : Int) * 1565087686611913347569921368137354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK) = N3.frac (54566660118086860233828519262085006216663161) (50082805971581227122237483780395328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50082805971581227122237483780395328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197949598168 : Int)-1) * 50082805971581227122237483780395328800000000 < (54566660118086860233828519262085006216663161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5865021968643709637091336602549176603559935 rfl
  have hInt18 : (54566660118086860233828519262085006216663161 : Int) * 1099511627776 ≤ (1197949598168 : Int) * 50082805971581227122237483780395328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217784002937517485146147177846152196440064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK)) = N3.frac (1197949598168) 1099511627776 := root129_rup_cert (1197949598168 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F03LogUp = N3.frac (149743699771) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197949598168 : Int) * 137438953472 = (149743699771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082F03LogArgument / pow2z q11EdgeS000G037082F03LogK)) = q11EdgeS000G037082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F03LogY_exact : logCoordinate q11EdgeS000G037082F03LogDown = q11EdgeS000G037082F03LogY := by
  have hBridge1 : q11EdgeS000G037082F03LogDown = N3.frac (1197949598167) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197949598167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98437970391 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082F03LogDown - (1 : Rat)) = N3.frac (98437970391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197949598167 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297461225943 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082F03LogDown + (1 : Rat)) = N3.frac (2297461225943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98437970391 : Int) * 1099511627776 * (2297461225943 : Int) = (98437970391 : Int) * 1099511627776 * (2297461225943 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082F03LogDown - (1 : Rat)) / (q11EdgeS000G037082F03LogDown + (1 : Rat))) = N3.frac (98437970391) (2297461225943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082F03LogDown = ((q11EdgeS000G037082F03LogDown - (1 : Rat)) / (q11EdgeS000G037082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082F03LogDown = N3.frac (98437970391) (2297461225943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt23 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98437970391 : Int) * 2297461225943 = (98437970391 : Int) * 2297461225943 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082F03LogDown = q11EdgeS000G037082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082F03LogH0 : Rat := ((1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588 : Rat) / 1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865)
def q11EdgeS000G037082F03LogH1 : Rat := ((299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049 : Rat) / 896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155)
def q11EdgeS000G037082F03LogH2 : Rat := ((11338348399068809995794043479182633597788916572136220796462129836186538583648 : Rat) / 56617393641791435086267332120782783384523939052522755360342679312502884770865)
def q11EdgeS000G037082F03LogH3 : Rat := ((306906470874432119922993877124567950845990283446295 : Rat) / 2145277547478781395567533398971867827822355102468077)
def q11EdgeS000G037082F03LogH4 : Rat := ((58148819237958931992867668 : Rat) / 522554480386439737127685651)
def q11EdgeS000G037082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F03LogP1 : Rat := ((9690034014699392692881 : Rat) / 5278328084711512496239249)
def q11EdgeS000G037082F03LogP2 : Rat := ((93896759206031230162809041447523336788080161 : Rat) / 27860747369854303838539394791842439322368248084001)
def q11EdgeS000G037082F03LogP3 : Rat := ((909862790576480961497787378973389057088631958612902331023882033841 : Rat) / 147058165303354376847447615898137099700062179357201961974916050162345155249)
def q11EdgeS000G037082F03LogP4 : Rat := ((8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921 : Rat) / 776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001)
def q11EdgeS000G037082F03LogP5 : Rat := ((85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401 : Rat) / 4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249)
def q11EdgeS000G037082F03LogP6 : Rat := ((827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281 : Rat) / 21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001)
theorem q11EdgeS000G037082F03LogH6_exact : hsum (q11EdgeS000G037082F03LogY ^ 2) 6 0 = q11EdgeS000G037082F03LogH6 := by
  have hBridge1 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt2 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge6 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge8 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082F03LogH5_exact : hsum (q11EdgeS000G037082F03LogY ^ 2) 5 1 = q11EdgeS000G037082F03LogH5 := by
  have hBridge1 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt2 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge6 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge8 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9690034014699392692881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5278328084711512496239249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH6)) = q11EdgeS000G037082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 5 0 q11EdgeS000G037082F03LogH6 q11EdgeS000G037082F03LogH5 q11EdgeS000G037082F03LogH6_exact hBridge32
theorem q11EdgeS000G037082F03LogH4_exact : hsum (q11EdgeS000G037082F03LogY ^ 2) 4 2 = q11EdgeS000G037082F03LogH4 := by
  have hBridge1 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt2 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge6 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge8 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogH4 = N3.frac (58148819237958931992867668) (522554480386439737127685651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58061608931826637458631739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9690034014699392692881 : Int) * (1 : Int) * (58061608931826637458631739 : Int) = (9690034014699392692881 : Int) * 5278328084711512496239249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH5) = N3.frac (9690034014699392692881) (58061608931826637458631739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58061608931826637458631739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522554480386439737127685651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58061608931826637458631739 + (9690034014699392692881 : Int) * 9) * (522554480386439737127685651 : Int) = (58148819237958931992867668 : Int) * 9 * 58061608931826637458631739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH5)) = N3.frac (58148819237958931992867668) (522554480386439737127685651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522554480386439737127685651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522554480386439737127685651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58148819237958931992867668 : Int) * 522554480386439737127685651 = (58148819237958931992867668 : Int) * 522554480386439737127685651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH5)) = q11EdgeS000G037082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 4 1 q11EdgeS000G037082F03LogH5 q11EdgeS000G037082F03LogH4 q11EdgeS000G037082F03LogH5_exact hBridge32
theorem q11EdgeS000G037082F03LogH3_exact : hsum (q11EdgeS000G037082F03LogY ^ 2) 3 3 = q11EdgeS000G037082F03LogH3 := by
  have hBridge1 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt2 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge6 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge8 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogH3 = N3.frac (306906470874432119922993877124567950845990283446295) (2145277547478781395567533398971867827822355102468077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F03LogH4 = N3.frac (58148819237958931992867668) (522554480386439737127685651) := rfl
  have hInt19 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522554480386439737127685651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306468221068397342223933342710266832546050728924011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9690034014699392692881 : Int) * (58148819237958931992867668 : Int) * (306468221068397342223933342710266832546050728924011 : Int) = (62607115147825385580076344900159757134222074612 : Int) * 5278328084711512496239249 * 522554480386439737127685651 := rfl
  have hBridge23 : ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH4) = N3.frac (62607115147825385580076344900159757134222074612) (306468221068397342223933342710266832546050728924011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306468221068397342223933342710266832546050728924011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2145277547478781395567533398971867827822355102468077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306468221068397342223933342710266832546050728924011 + (62607115147825385580076344900159757134222074612 : Int) * 7) * (2145277547478781395567533398971867827822355102468077 : Int) = (306906470874432119922993877124567950845990283446295 : Int) * 7 * 306468221068397342223933342710266832546050728924011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH4)) = N3.frac (306906470874432119922993877124567950845990283446295) (2145277547478781395567533398971867827822355102468077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2145277547478781395567533398971867827822355102468077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2145277547478781395567533398971867827822355102468077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306906470874432119922993877124567950845990283446295 : Int) * 2145277547478781395567533398971867827822355102468077 = (306906470874432119922993877124567950845990283446295 : Int) * 2145277547478781395567533398971867827822355102468077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH4)) = q11EdgeS000G037082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 3 2 q11EdgeS000G037082F03LogH4 q11EdgeS000G037082F03LogH3 q11EdgeS000G037082F03LogH4_exact hBridge32
theorem q11EdgeS000G037082F03LogH2_exact : hsum (q11EdgeS000G037082F03LogY ^ 2) 2 4 = q11EdgeS000G037082F03LogH2 := by
  have hBridge1 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt2 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge6 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge8 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogH2 = N3.frac (11338348399068809995794043479182633597788916572136220796462129836186538583648) (56617393641791435086267332120782783384523939052522755360342679312502884770865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F03LogH3 = N3.frac (306906470874432119922993877124567950845990283446295) (2145277547478781395567533398971867827822355102468077) := rfl
  have hInt19 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2145277547478781395567533398971867827822355102468077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11323478728358287017253466424156556676904787810504551072068535862500576954173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9690034014699392692881 : Int) * (306906470874432119922993877124567950845990283446295 : Int) * (11323478728358287017253466424156556676904787810504551072068535862500576954173 : Int) = (2973934142104595708115411005215384176825752326333944878718794737192325895 : Int) * 5278328084711512496239249 * 2145277547478781395567533398971867827822355102468077 := rfl
  have hBridge23 : ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH3) = N3.frac (2973934142104595708115411005215384176825752326333944878718794737192325895) (11323478728358287017253466424156556676904787810504551072068535862500576954173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11323478728358287017253466424156556676904787810504551072068535862500576954173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56617393641791435086267332120782783384523939052522755360342679312502884770865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11323478728358287017253466424156556676904787810504551072068535862500576954173 + (2973934142104595708115411005215384176825752326333944878718794737192325895 : Int) * 5) * (56617393641791435086267332120782783384523939052522755360342679312502884770865 : Int) = (11338348399068809995794043479182633597788916572136220796462129836186538583648 : Int) * 5 * 11323478728358287017253466424156556676904787810504551072068535862500576954173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH3)) = N3.frac (11338348399068809995794043479182633597788916572136220796462129836186538583648) (56617393641791435086267332120782783384523939052522755360342679312502884770865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56617393641791435086267332120782783384523939052522755360342679312502884770865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56617393641791435086267332120782783384523939052522755360342679312502884770865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11338348399068809995794043479182633597788916572136220796462129836186538583648 : Int) * 56617393641791435086267332120782783384523939052522755360342679312502884770865 = (11338348399068809995794043479182633597788916572136220796462129836186538583648 : Int) * 56617393641791435086267332120782783384523939052522755360342679312502884770865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH3)) = q11EdgeS000G037082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 2 3 q11EdgeS000G037082F03LogH3 q11EdgeS000G037082F03LogH2 q11EdgeS000G037082F03LogH3_exact hBridge32
theorem q11EdgeS000G037082F03LogH1_exact : hsum (q11EdgeS000G037082F03LogY ^ 2) 1 5 = q11EdgeS000G037082F03LogH1 := by
  have hBridge1 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt2 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge6 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge8 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogH1 = N3.frac (299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049) (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F03LogH2 = N3.frac (11338348399068809995794043479182633597788916572136220796462129836186538583648) (56617393641791435086267332120782783384523939052522755360342679312502884770865) := rfl
  have hInt19 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56617393641791435086267332120782783384523939052522755360342679312502884770865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298845178942634750967139030565940049455694783093550326456534612736601604887245751706015546907584680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9690034014699392692881 : Int) * (11338348399068809995794043479182633597788916572136220796462129836186538583648 : Int) * (298845178942634750967139030565940049455694783093550326456534612736601604887245751706015546907584680385 : Int) = (109868981657489172805395188507649146833438937152975399967934008129127850508339662822931782392609888 : Int) * 5278328084711512496239249 * 56617393641791435086267332120782783384523939052522755360342679312502884770865 := rfl
  have hBridge23 : ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH2) = N3.frac (109868981657489172805395188507649146833438937152975399967934008129127850508339662822931782392609888) (298845178942634750967139030565940049455694783093550326456534612736601604887245751706015546907584680385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298845178942634750967139030565940049455694783093550326456534612736601604887245751706015546907584680385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298845178942634750967139030565940049455694783093550326456534612736601604887245751706015546907584680385 + (109868981657489172805395188507649146833438937152975399967934008129127850508339662822931782392609888 : Int) * 3) * (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 : Int) = (299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049 : Int) * 3 * 298845178942634750967139030565940049455694783093550326456534612736601604887245751706015546907584680385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH2)) = N3.frac (299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049) (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049 : Int) * 896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 = (299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049 : Int) * 896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH2)) = q11EdgeS000G037082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 1 4 q11EdgeS000G037082F03LogH2 q11EdgeS000G037082F03LogH1 q11EdgeS000G037082F03LogH2_exact hBridge32
theorem q11EdgeS000G037082F03LogH0_exact : hsum (q11EdgeS000G037082F03LogY ^ 2) 0 6 = q11EdgeS000G037082F03LogH0 := by
  have hBridge1 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt2 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge6 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge8 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F03LogH0 = N3.frac (1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588) (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F03LogH1 = N3.frac (299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049) (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155) := rfl
  have hInt19 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9690034014699392692881 : Int) * (299174785887607218485555216131462996896195099905009252656438414760988988438770770694484342254762510049 : Int) * (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) = (966337950530440595780329940110408173572368940656368087656976447882276914624454797663175914646851112843358404645430977753723 : Int) * 5278328084711512496239249 * 896535536827904252901417091697820148367084349280650979369603838209804814661737255118046640722754041155 := rfl
  have hBridge23 : ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH1) = N3.frac (966337950530440595780329940110408173572368940656368087656976447882276914624454797663175914646851112843358404645430977753723) (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 + (966337950530440595780329940110408173572368940656368087656976447882276914624454797663175914646851112843358404645430977753723 : Int) * 1) * (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) = (1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588 : Int) * 1 * 1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH1)) = N3.frac (1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588) (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588 : Int) * 1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 = (1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588 : Int) * 1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F03LogY ^ 2) * q11EdgeS000G037082F03LogH1)) = q11EdgeS000G037082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 0 5 q11EdgeS000G037082F03LogH1 q11EdgeS000G037082F03LogH0 q11EdgeS000G037082F03LogH1_exact hBridge32
theorem q11EdgeS000G037082F03LogP0_exact : (q11EdgeS000G037082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F03LogP0 := by
  have hBridge1 : q11EdgeS000G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082F03LogP1_exact : (q11EdgeS000G037082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F03LogP1 := by
  have hBridge1 : q11EdgeS000G037082F03LogP1 = N3.frac (9690034014699392692881) (5278328084711512496239249) := rfl
  have hBridge2 : q11EdgeS000G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt4 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge8 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge10 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9690034014699392692881 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 1 * 5278328084711512496239249 := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogP0 * (q11EdgeS000G037082F03LogY ^ 2)) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9690034014699392692881 : Int) * 5278328084711512496239249 = (9690034014699392692881 : Int) * 5278328084711512496239249 := rfl
  have hBridge19 : (q11EdgeS000G037082F03LogP0 * (q11EdgeS000G037082F03LogY ^ 2)) = q11EdgeS000G037082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 0 q11EdgeS000G037082F03LogP0 q11EdgeS000G037082F03LogP1 q11EdgeS000G037082F03LogP0_exact hBridge19
theorem q11EdgeS000G037082F03LogP2_exact : (q11EdgeS000G037082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F03LogP2 := by
  have hBridge1 : q11EdgeS000G037082F03LogP2 = N3.frac (93896759206031230162809041447523336788080161) (27860747369854303838539394791842439322368248084001) := rfl
  have hBridge2 : q11EdgeS000G037082F03LogP1 = N3.frac (9690034014699392692881) (5278328084711512496239249) := rfl
  have hBridge3 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt4 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge8 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge10 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge9.trans hBridge8
  have hInt11 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27860747369854303838539394791842439322368248084001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9690034014699392692881 : Int) * (9690034014699392692881 : Int) * (27860747369854303838539394791842439322368248084001 : Int) = (93896759206031230162809041447523336788080161 : Int) * 5278328084711512496239249 * 5278328084711512496239249 := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogP1 * (q11EdgeS000G037082F03LogY ^ 2)) = N3.frac (93896759206031230162809041447523336788080161) (27860747369854303838539394791842439322368248084001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27860747369854303838539394791842439322368248084001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27860747369854303838539394791842439322368248084001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93896759206031230162809041447523336788080161 : Int) * 27860747369854303838539394791842439322368248084001 = (93896759206031230162809041447523336788080161 : Int) * 27860747369854303838539394791842439322368248084001 := rfl
  have hBridge19 : (q11EdgeS000G037082F03LogP1 * (q11EdgeS000G037082F03LogY ^ 2)) = q11EdgeS000G037082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 1 q11EdgeS000G037082F03LogP1 q11EdgeS000G037082F03LogP2 q11EdgeS000G037082F03LogP1_exact hBridge19
theorem q11EdgeS000G037082F03LogP3_exact : (q11EdgeS000G037082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F03LogP3 := by
  have hBridge1 : q11EdgeS000G037082F03LogP3 = N3.frac (909862790576480961497787378973389057088631958612902331023882033841) (147058165303354376847447615898137099700062179357201961974916050162345155249) := rfl
  have hBridge2 : q11EdgeS000G037082F03LogP2 = N3.frac (93896759206031230162809041447523336788080161) (27860747369854303838539394791842439322368248084001) := rfl
  have hBridge3 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt4 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge8 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge10 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge9.trans hBridge8
  have hInt11 : (27860747369854303838539394791842439322368248084001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147058165303354376847447615898137099700062179357201961974916050162345155249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93896759206031230162809041447523336788080161 : Int) * (9690034014699392692881 : Int) * (147058165303354376847447615898137099700062179357201961974916050162345155249 : Int) = (909862790576480961497787378973389057088631958612902331023882033841 : Int) * 27860747369854303838539394791842439322368248084001 * 5278328084711512496239249 := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogP2 * (q11EdgeS000G037082F03LogY ^ 2)) = N3.frac (909862790576480961497787378973389057088631958612902331023882033841) (147058165303354376847447615898137099700062179357201961974916050162345155249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147058165303354376847447615898137099700062179357201961974916050162345155249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147058165303354376847447615898137099700062179357201961974916050162345155249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (909862790576480961497787378973389057088631958612902331023882033841 : Int) * 147058165303354376847447615898137099700062179357201961974916050162345155249 = (909862790576480961497787378973389057088631958612902331023882033841 : Int) * 147058165303354376847447615898137099700062179357201961974916050162345155249 := rfl
  have hBridge19 : (q11EdgeS000G037082F03LogP2 * (q11EdgeS000G037082F03LogY ^ 2)) = q11EdgeS000G037082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 2 q11EdgeS000G037082F03LogP2 q11EdgeS000G037082F03LogP3 q11EdgeS000G037082F03LogP2_exact hBridge19
theorem q11EdgeS000G037082F03LogP4_exact : (q11EdgeS000G037082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F03LogP4 := by
  have hBridge1 : q11EdgeS000G037082F03LogP4 = N3.frac (8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921) (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001) := rfl
  have hBridge2 : q11EdgeS000G037082F03LogP3 = N3.frac (909862790576480961497787378973389057088631958612902331023882033841) (147058165303354376847447615898137099700062179357201961974916050162345155249) := rfl
  have hBridge3 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt4 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge8 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge10 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge9.trans hBridge8
  have hInt11 : (147058165303354376847447615898137099700062179357201961974916050162345155249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (909862790576480961497787378973389057088631958612902331023882033841 : Int) * (9690034014699392692881 : Int) * (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 : Int) = (8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921 : Int) * 147058165303354376847447615898137099700062179357201961974916050162345155249 * 5278328084711512496239249 := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogP3 * (q11EdgeS000G037082F03LogY ^ 2)) = N3.frac (8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921) (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921 : Int) * 776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 = (8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921 : Int) * 776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 := rfl
  have hBridge19 : (q11EdgeS000G037082F03LogP3 * (q11EdgeS000G037082F03LogY ^ 2)) = q11EdgeS000G037082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 3 q11EdgeS000G037082F03LogP3 q11EdgeS000G037082F03LogP4 q11EdgeS000G037082F03LogP3_exact hBridge19
theorem q11EdgeS000G037082F03LogP5_exact : (q11EdgeS000G037082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F03LogP5 := by
  have hBridge1 : q11EdgeS000G037082F03LogP5 = N3.frac (85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401) (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249) := rfl
  have hBridge2 : q11EdgeS000G037082F03LogP4 = N3.frac (8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921) (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001) := rfl
  have hBridge3 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt4 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge8 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge10 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge9.trans hBridge8
  have hInt11 : (776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8816601389395410572590490458038613958147604941562579594307899457008623993344532161785921 : Int) * (9690034014699392692881 : Int) * (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 : Int) = (85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401 : Int) * 776221244006843509005555923547896232352453982061169679107882111004160012694144809626014407552168001 * 5278328084711512496239249 := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogP4 * (q11EdgeS000G037082F03LogY ^ 2)) = N3.frac (85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401) (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401 : Int) * 4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 = (85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401 : Int) * 4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 := rfl
  have hBridge19 : (q11EdgeS000G037082F03LogP4 * (q11EdgeS000G037082F03LogY ^ 2)) = q11EdgeS000G037082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 4 q11EdgeS000G037082F03LogP4 q11EdgeS000G037082F03LogP5 q11EdgeS000G037082F03LogP4_exact hBridge19
theorem q11EdgeS000G037082F03LogP6_exact : (q11EdgeS000G037082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F03LogP6 := by
  have hBridge1 : q11EdgeS000G037082F03LogP6 = N3.frac (827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281) (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001) := rfl
  have hBridge2 : q11EdgeS000G037082F03LogP5 = N3.frac (85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401) (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249) := rfl
  have hBridge3 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hInt4 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge8 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge10 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge9.trans hBridge8
  have hInt11 : (4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85433167357287453931684690908203290229365625666045526228985861709749599487532885492168145646565461650422728401 : Int) * (9690034014699392692881 : Int) * (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 : Int) = (827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281 : Int) * 4097150392191029896734377165876752478060966312814105233319976538090184274464501695202862321330741843972058709595289138071249 * 5278328084711512496239249 := rfl
  have hBridge15 : (q11EdgeS000G037082F03LogP5 * (q11EdgeS000G037082F03LogY ^ 2)) = N3.frac (827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281) (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281 : Int) * 21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 = (827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281 : Int) * 21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 := rfl
  have hBridge19 : (q11EdgeS000G037082F03LogP5 * (q11EdgeS000G037082F03LogY ^ 2)) = q11EdgeS000G037082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03LogY ^ 2) 5 q11EdgeS000G037082F03LogP5 q11EdgeS000G037082F03LogP6 q11EdgeS000G037082F03LogP5_exact hBridge19
def q11EdgeS000G037082F03LogPositive : QI := ⟨((3904894901057 : Rat) / 1099511627776), ((3904894901059 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F03LogPositive_exact : logPos q11EdgeS000G037082F03LogArgument q11EdgeS000G037082F03LogK = q11EdgeS000G037082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082F03LogArgument q11EdgeS000G037082F03LogK q11EdgeS000G037082F03LogDown q11EdgeS000G037082F03LogUp q11EdgeS000G037082F03LogY q11EdgeS000G037082F03LogH0 q11EdgeS000G037082F03LogP6 q11EdgeS000G037082F03LogPositive
    q11EdgeS000G037082F03LogDown_exact q11EdgeS000G037082F03LogUp_exact q11EdgeS000G037082F03LogY_exact q11EdgeS000G037082F03LogH0_exact q11EdgeS000G037082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F03LogDown = N3.frac (1197949598167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082F03LogUp = N3.frac (149743699771) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G037082F03LogY = N3.frac (98437970391) (2297461225943) := rfl
  have hBridge7 : q11EdgeS000G037082F03LogH0 = N3.frac (1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588) (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865) := rfl
  have hBridge8 : q11EdgeS000G037082F03LogP6 = N3.frac (827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281) (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197949598167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197949598166 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297461225943 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297461225942 rfl
  have hInt15 : (0 : Int) * 2297461225943 ≤ (98437970391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98437970391 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G037082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98437970391 : Int) * (1578369238944076950838515538802660112227044399374086882915847943612603222583457607450765169626982461042085961598831749135184588 : Int) * (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 : Int) = (155371464409242250991467355231049667719442533655028743513131723617995673599101582488642122758034992014737168892742562741560040329863533908 : Int) * 2297461225943 * 1577402900993546510242735208862549704053472030433430514828190967164720945668833152653101993712335609929242603194186318157430865 := rfl
  have hBridge21 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0) = N3.frac (155371464409242250991467355231049667719442533655028743513131723617995673599101582488642122758034992014737168892742562741560040329863533908) (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (155371464409242250991467355231049667719442533655028743513131723617995673599101582488642122758034992014737168892742562741560040329863533908 : Int) * (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 : Int) = (310742928818484501982934710462099335438885067310057487026263447235991347198203164977284245516069984029474337785485125483120080659727067816 : Int) * 1 * 3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) = N3.frac (310742928818484501982934710462099335438885067310057487026263447235991347198203164977284245516069984029474337785485125483120080659727067816) (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49685135367749539710371742192110261437318228175669782167881908321080994787216802041139650748533288604356013788246801079812708433214253427831170949175789414861943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98437970391 : Int) * (827850297675621252352849105888443620932557211073272975110313142488206953315928668560473304293937042089208450776909918282382669213281 : Int) * (49685135367749539710371742192110261437318228175669782167881908321080994787216802041139650748533288604356013788246801079812708433214253427831170949175789414861943 : Int) = (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871 : Int) * 2297461225943 * 21626103982388701099832140607712999745727969539702811259390093647163136116885700511840601429896864290261643376605875633732781588339642332821912252001 := rfl
  have hBridge31 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) = N3.frac (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871) (49685135367749539710371742192110261437318228175669782167881908321080994787216802041139650748533288604356013788246801079812708433214253427831170949175789414861943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297461225943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98437970391 : Int) * (98437970391 : Int) * (5278328084711512496239249 : Int) = (9690034014699392692881 : Int) * 2297461225943 * 2297461225943 := rfl
  have hBridge36 : (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) = N3.frac (9690034014699392692881) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G037082F03LogY ^ 2) = (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogY) := pow_two q11EdgeS000G037082F03LogY
  have hBridge38 : (q11EdgeS000G037082F03LogY ^ 2) = N3.frac (9690034014699392692881) (5278328084711512496239249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5278328084711512496239249 - (9690034014699392692881 : Int) * 1) * (5278328084711512496239249 : Int) = (5268638050696813103546368 : Int) * 1 * 5278328084711512496239249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2)) = N3.frac (5268638050696813103546368) (5278328084711512496239249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49685135367749539710371742192110261437318228175669782167881908321080994787216802041139650748533288604356013788246801079812708433214253427831170949175789414861943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5278328084711512496239249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49593922649629015645144149151652906702910688876191279866699986260336637926573310660971420877424349579154953439743068340771885949927454178016966827148696119934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5268638050696813103546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871 : Int) * 5278328084711512496239249 * (49593922649629015645144149151652906702910688876191279866699986260336637926573310660971420877424349579154953439743068340771885949927454178016966827148696119934976 : Int) = (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871 : Int) * 49685135367749539710371742192110261437318228175669782167881908321080994787216802041139650748533288604356013788246801079812708433214253427831170949175789414861943 * (5268638050696813103546368 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))) = N3.frac (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871) (49593922649629015645144149151652906702910688876191279866699986260336637926573310660971420877424349579154953439743068340771885949927454178016966827148696119934976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49593922649629015645144149151652906702910688876191279866699986260336637926573310660971420877424349579154953439743068340771885949927454178016966827148696119934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871 : Int) * (24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 : Int) = (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871 : Int) * 1 * 49593922649629015645144149151652906702910688876191279866699986260336637926573310660971420877424349579154953439743068340771885949927454178016966827148696119934976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2)))) = N3.frac (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871) (24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G037082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G037082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G037082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G037082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149743699771 : Int) * 1099511627776 - (1197949598167 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G037082F03LogUp - q11EdgeS000G037082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197949598167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197949598167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197949598167 : Int) = (1 : Int) * 1099511627776 * (1197949598167 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G037082F03LogUp - q11EdgeS000G037082F03LogDown) / q11EdgeS000G037082F03LogDown) = N3.frac (1) (1197949598167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((310742928818484501982934710462099335438885067310057487026263447235991347198203164977284245516069984029474337785485125483120080659727067816 : Int) * 24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 - (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871 : Int) * 3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695) * (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 : Int) = (116942287054145619454922942030550945009504348147279804728510851417267943922875999061961134267898940113395353782213665352725130321493281804479620299821810594648687 : Int) * 3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 * 24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) = N3.frac (116942287054145619454922942030550945009504348147279804728510851417267943922875999061961134267898940113395353782213665352725130321493281804479620299821810594648687) (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G037082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (26013047654434164624051363023194407164193037874131397177395813410935545787444420684370309336264984386954521552904784762787377617321109578999835734302313676800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((116942287054145619454922942030550945009504348147279804728510851417267943922875999061961134267898940113395353782213665352725130321493281804479620299821810594648687 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840) * (26013047654434164624051363023194407164193037874131397177395813410935545787444420684370309336264984386954521552904784762787377617321109578999835734302313676800000000000000000000 : Int) = (92384850310519614267067666035314284704477010109496506621996035962935832922926214355034451249007854953644304339043429835310270649798167828669841274937360608677884289655817094003 : Int) * 1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) + ((q11EdgeS000G037082F03LogK : Rat) * L2.lo)) = N3.frac (92384850310519614267067666035314284704477010109496506621996035962935832922926214355034451249007854953644304339043429835310270649798167828669841274937360608677884289655817094003) (26013047654434164624051363023194407164193037874131397177395813410935545787444420684370309336264984386954521552904784762787377617321109578999835734302313676800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((310742928818484501982934710462099335438885067310057487026263447235991347198203164977284245516069984029474337785485125483120080659727067816 : Int) * 24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 + (81491903090773340961640099369937436906431894551544382455369485078992280137193705544423923721032507709995622258204439482355414768948502341962871 : Int) * 3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695) * (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 : Int) = (116942287054145628419032282015618450789915278840397864436019252087150014013519357751111949359206550000026963095789513452243578723981624863575244884157068210564497 : Int) * 3624022002722678018153663839462883601655461687465250676248281259439178642655807710980717369476160048069892354619979986204328555978166930695 * 24796961324814507822572074575826453351455344438095639933349993130168318963286655330485710438712174789577476719871534170385942974963727089008483413574348059967488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) = N3.frac (116942287054145628419032282015618450789915278840397864436019252087150014013519357751111949359206550000026963095789513452243578723981624863575244884157068210564497) (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197949598167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194833267552113990034494871667207847761434849156465742333464231737036791854395149025244867732738516203823031370419197053032409089000712842209512535227020471173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((116942287054145628419032282015618450789915278840397864436019252087150014013519357751111949359206550000026963095789513452243578723981624863575244884157068210564497 : Int) * 1197949598167 + (1 : Int) * 1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840) * (194833267552113990034494871667207847761434849156465742333464231737036791854395149025244867732738516203823031370419197053032409089000712842209512535227020471173120 : Int) = (16706041007897728726445821970053659035548147797378919990790738932714395165534938726659051596784628004259400015760919299293789271937132666809552283772851100651431 : Int) * 1363832872864797930241464101670454934330043944095260196334249622159257542980766043176714074129169613426761219592934379371226863623004989895466587746589143298211840 * 1197949598167 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) + ((q11EdgeS000G037082F03LogUp - q11EdgeS000G037082F03LogDown) / q11EdgeS000G037082F03LogDown)) = N3.frac (16706041007897728726445821970053659035548147797378919990790738932714395165534938726659051596784628004259400015760919299293789271937132666809552283772851100651431) (194833267552113990034494871667207847761434849156465742333464231737036791854395149025244867732738516203823031370419197053032409089000712842209512535227020471173120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G037082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (194833267552113990034494871667207847761434849156465742333464231737036791854395149025244867732738516203823031370419197053032409089000712842209512535227020471173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3716149664919166374864480431884915309170433982018771025342259058705077969634917240624329905180712055279217364700683537541053945331587082714262247757473382400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16706041007897728726445821970053659035548147797378919990790738932714395165534938726659051596784628004259400015760919299293789271937132666809552283772851100651431 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 194833267552113990034494871667207847761434849156465742333464231737036791854395149025244867732738516203823031370419197053032409089000712842209512535227020471173120) * (3716149664919166374864480431884915309170433982018771025342259058705077969634917240624329905180712055279217364700683537541053945331587082714262247757473382400000000000000000000 : Int) = (13197835758648761297286590099760966240486756119241701824357115367142212242036693374940814296909006151269995880207603432679803898740957805676620358712711508450207636109051974091 : Int) * 194833267552113990034494871667207847761434849156465742333464231737036791854395149025244867732738516203823031370419197053032409089000712842209512535227020471173120 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) + ((q11EdgeS000G037082F03LogUp - q11EdgeS000G037082F03LogDown) / q11EdgeS000G037082F03LogDown)) + ((q11EdgeS000G037082F03LogK : Rat) * L2.hi)) = N3.frac (13197835758648761297286590099760966240486756119241701824357115367142212242036693374940814296909006151269995880207603432679803898740957805676620358712711508450207636109051974091) (3716149664919166374864480431884915309170433982018771025342259058705077969634917240624329905180712055279217364700683537541053945331587082714262247757473382400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (26013047654434164624051363023194407164193037874131397177395813410935545787444420684370309336264984386954521552904784762787377617321109578999835734302313676800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904894901057 : Int) * 26013047654434164624051363023194407164193037874131397177395813410935545787444420684370309336264984386954521552904784762787377617321109578999835734302313676800000000000000000000 ≤ (92384850310519614267067666035314284704477010109496506621996035962935832922926214355034451249007854953644304339043429835310270649798167828669841274937360608677884289655817094003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8796942203705857882844515667271917507536190892230741605821511457899633464544171372603355461127846243877841753541147653090156277194176368242409390408830193644931814564537827328 rfl
  have hInt114 : (92384850310519614267067666035314284704477010109496506621996035962935832922926214355034451249007854953644304339043429835310270649798167828669841274937360608677884289655817094003 : Int) * 1099511627776 < ((3904894901057 : Int)+1) * 26013047654434164624051363023194407164193037874131397177395813410935545787444420684370309336264984386954521552904784762787377617321109578999835734302313676800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17216105450728306741206847355922489656656846981900655571574301953035912322900249311766953875137138143076679799363637109697221340126933210757426343893483483155068185435462172671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) + ((q11EdgeS000G037082F03LogK : Rat) * L2.lo))) = N3.frac (3904894901057) 1099511627776 := root129_rdn_cert (3904894901057 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3716149664919166374864480431884915309170433982018771025342259058705077969634917240624329905180712055279217364700683537541053945331587082714262247757473382400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904894901059 : Int)-1) * 3716149664919166374864480431884915309170433982018771025342259058705077969634917240624329905180712055279217364700683537541053945331587082714262247757473382400000000000000000000 < (13197835758648761297286590099760966240486756119241701824357115367142212242036693374940814296909006151269995880207603432679803898740957805676620358712711508450207636109051974091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951369281372278340842744938385010963262493576702864425987995683723539492008712015167196027742742019324806966313144036513311523214001632210748651859578444248811080981587951615 rfl
  have hInt118 : (13197835758648761297286590099760966240486756119241701824357115367142212242036693374940814296909006151269995880207603432679803898740957805676620358712711508450207636109051974091 : Int) * 1099511627776 ≤ (3904894901059 : Int) * 3716149664919166374864480431884915309170433982018771025342259058705077969634917240624329905180712055279217364700683537541053945331587082714262247757473382400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2764780383546888034021735493499904345907940405315906599354263374981538477626205225457133877437970035954410398387539501027742422117585450503513595897894938151188919018412048384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) + ((q11EdgeS000G037082F03LogUp - q11EdgeS000G037082F03LogDown) / q11EdgeS000G037082F03LogDown)) + ((q11EdgeS000G037082F03LogK : Rat) * L2.hi))) = N3.frac (3904894901059) 1099511627776 := root129_rup_cert (3904894901059 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G037082F03LogPositive.lo = N3.frac (3904894901057) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G037082F03LogPositive.hi = N3.frac (3904894901059) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904894901057 : Int) * 1099511627776 = (3904894901057 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) + ((q11EdgeS000G037082F03LogK : Rat) * L2.lo))) = q11EdgeS000G037082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904894901059 : Int) * 1099511627776 = (3904894901059 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G037082F03LogY * q11EdgeS000G037082F03LogP6) / ((1 : Rat) - (q11EdgeS000G037082F03LogY ^ 2))))) + ((q11EdgeS000G037082F03LogUp - q11EdgeS000G037082F03LogDown) / q11EdgeS000G037082F03LogDown)) + ((q11EdgeS000G037082F03LogK : Rat) * L2.hi))) = q11EdgeS000G037082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G037082F03LogValue : QI := ⟨((3904894901057 : Rat) / 1099511627776), ((3904894901059 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F03LogValue_exact : logI q11EdgeS000G037082F03LogArgument = q11EdgeS000G037082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082F03LogArgument q11EdgeS000G037082F03LogK q11EdgeS000G037082F03LogPositive q11EdgeS000G037082F03LogValue q11EdgeS000G037082F03LogK_exact q11EdgeS000G037082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F03LogArgument = N3.frac (54566660118086860233828519262085006216663161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (54566660118086860233828519262085006216663161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54566660118086860233828519262085006216663160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F03LogPositive.lo = N3.frac (3904894901057) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082F03LogPositive.hi = N3.frac (3904894901059) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082F03LogValue.lo = N3.frac (3904894901057) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082F03LogValue.hi = N3.frac (3904894901059) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904894901057 : Int) * 1099511627776 = (3904894901057 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082F03LogPositive.lo = q11EdgeS000G037082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904894901059 : Int) * 1099511627776 = (3904894901059 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082F03LogPositive.hi = q11EdgeS000G037082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082F03AtanMagnitude : Rat := ((7386465858669690939381 : Rat) / 82354336825000000000)
def q11EdgeS000G037082F03AtanReduced : Rat := ((82354336825000000000 : Rat) / 7386465858669690939381)
def q11EdgeS000G037082F03AtanRatio : Rat := ((82354336825000000000 : Rat) / 7386465858669690939381)
def q11EdgeS000G037082F03AtanDown : Rat := ((1532355809 : Rat) / 137438953472)
def q11EdgeS000G037082F03AtanUp : Rat := ((12258846473 : Rat) / 1099511627776)
def q11EdgeS000G037082F03AtanIndex : Nat := 0
theorem q11EdgeS000G037082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082F03AtanArgument = q11EdgeS000G037082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082F03AtanArgument = N3.frac (7386465858669690939381) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (7386465858669690939381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7386465858669690939381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082F03AtanMagnitude = N3.frac (7386465858669690939381) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7386465858669690939381 : Int) * 82354336825000000000 = (7386465858669690939381 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082F03AtanArgument = q11EdgeS000G037082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082F03AtanMagnitude = q11EdgeS000G037082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G037082F03AtanMagnitude = N3.frac (7386465858669690939381) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (7386465858669690939381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7304111521844690939380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (7386465858669690939381 : Int) = (82354336825000000000 : Int) * 1 * (7386465858669690939381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082F03AtanMagnitude) = N3.frac (82354336825000000000) (7386465858669690939381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082F03AtanReduced = N3.frac (82354336825000000000) (7386465858669690939381) := rfl
  have hInt14 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 7386465858669690939381 = (82354336825000000000 : Int) * 7386465858669690939381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082F03AtanMagnitude) = q11EdgeS000G037082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082F03AtanIndex_exact : atIdx q11EdgeS000G037082F03AtanReduced = q11EdgeS000G037082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G037082F03AtanReduced = N3.frac (82354336825000000000) (7386465858669690939381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7386465858669690939381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7386465858669690939380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 7386465858669690939381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6727631164069690939380 rfl
  have hBridge13 : q11EdgeS000G037082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082F03AtanIndex]
theorem q11EdgeS000G037082F03AtanRatio_exact : (q11EdgeS000G037082F03AtanReduced - (q11EdgeS000G037082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082F03AtanReduced * ((q11EdgeS000G037082F03AtanIndex : Rat) / 4)) = q11EdgeS000G037082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G037082F03AtanReduced = N3.frac (82354336825000000000) (7386465858669690939381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 7386465858669690939381) * (7386465858669690939381 : Int) = (82354336825000000000 : Int) * 7386465858669690939381 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082F03AtanReduced - ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (7386465858669690939381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7386465858669690939381 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082F03AtanReduced * ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082F03AtanReduced * ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (7386465858669690939381 : Int) = (82354336825000000000 : Int) * 7386465858669690939381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F03AtanReduced - ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F03AtanReduced * ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (7386465858669690939381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082F03AtanRatio = N3.frac (82354336825000000000) (7386465858669690939381) := rfl
  have hInt35 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7386465858669690939381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 7386465858669690939381 = (82354336825000000000 : Int) * 7386465858669690939381 := rfl
  have hBridge38 : ((q11EdgeS000G037082F03AtanReduced - ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F03AtanReduced * ((q11EdgeS000G037082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082F03AtanDown_exact : rdn q11EdgeS000G037082F03AtanRatio = q11EdgeS000G037082F03AtanDown := by
  have hBridge1 : q11EdgeS000G037082F03AtanRatio = N3.frac (82354336825000000000) (7386465858669690939381) := rfl
  have hInt2 : 0 < (7386465858669690939381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12258846472 : Int) * 7386465858669690939381 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4767338265638862286168 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((12258846472 : Int)+1) * 7386465858669690939381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2619127593030828653212 rfl
  have hBridge5 : (rdn q11EdgeS000G037082F03AtanRatio) = N3.frac (12258846472) 1099511627776 := root129_rdn_cert (12258846472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12258846472 : Int) * 137438953472 = (1532355809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082F03AtanRatio) = q11EdgeS000G037082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082F03AtanUp_exact : rup q11EdgeS000G037082F03AtanRatio = q11EdgeS000G037082F03AtanUp := by
  have hBridge1 : q11EdgeS000G037082F03AtanRatio = N3.frac (82354336825000000000) (7386465858669690939381) := rfl
  have hInt2 : 0 < (7386465858669690939381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12258846473 : Int)-1) * 7386465858669690939381 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4767338265638862286167 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (12258846473 : Int) * 7386465858669690939381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2619127593030828653213 rfl
  have hBridge5 : (rup q11EdgeS000G037082F03AtanRatio) = N3.frac (12258846473) 1099511627776 := root129_rup_cert (12258846473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F03AtanUp = N3.frac (12258846473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12258846473 : Int) * 1099511627776 = (12258846473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082F03AtanRatio) = q11EdgeS000G037082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082F03AtanH0 : Rat := ((8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G037082F03AtanH1 : Rat := ((147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G037082F03AtanH2 : Rat := ((4670396071759220366555044681738360922117976350517422586205010229308677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G037082F03AtanH3 : Rat := ((35320965435664347427999732993942947590483391679 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G037082F03AtanH4 : Rat := ((207762992217336005002295 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G037082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F03AtanP1 : Rat := ((2348114325376044481 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G037082F03AtanP2 : Rat := ((5513640885036196490487990101690559361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G037082F03AtanP3 : Rat := ((12946659147132545347863392973717386827350309942506936641 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G037082F03AtanP4 : Rat := ((30400235809142732124697501838236398580568165939357648246118643153064728321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G037082F03AtanP5 : Rat := ((71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G037082F03AtanP6 : Rat := ((167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G037082F03AtanH6_exact : hsum (-q11EdgeS000G037082F03AtanDown ^ 2) 6 0 = q11EdgeS000G037082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge8 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (-2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082F03AtanH5_exact : hsum (-q11EdgeS000G037082F03AtanDown ^ 2) 5 1 = q11EdgeS000G037082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge8 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (-2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2348114325376044481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH6)) = q11EdgeS000G037082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F03AtanDown ^ 2) 5 0 q11EdgeS000G037082F03AtanH6 q11EdgeS000G037082F03AtanH5 q11EdgeS000G037082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f685025baf00322e : q11EdgeS000G037082F03AtanH4 = N3.frac (207762992217336005002295) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanH4_exact : hsum (-q11EdgeS000G037082F03AtanDown ^ 2) 4 2 = q11EdgeS000G037082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge8 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (-2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F03AtanH4 = N3.frac (207762992217336005002295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f685025baf00322e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2348114325376044481 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-2348114325376044481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH5) = N3.frac (-2348114325376044481) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-2348114325376044481 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207762992217336005002295 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH5)) = N3.frac (207762992217336005002295) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207762992217336005002295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207762992217336005002295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH5)) = q11EdgeS000G037082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F03AtanDown ^ 2) 4 1 q11EdgeS000G037082F03AtanH5 q11EdgeS000G037082F03AtanH4 q11EdgeS000G037082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f55af7d985cc94e : q11EdgeS000G037082F03AtanH3 = N3.frac (35320965435664347427999732993942947590483391679) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanH3_exact : hsum (-q11EdgeS000G037082F03AtanDown ^ 2) 3 3 = q11EdgeS000G037082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge8 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (-2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F03AtanH3 = N3.frac (35320965435664347427999732993942947590483391679) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5f55af7d985cc94e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F03AtanH4 = N3.frac (207762992217336005002295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f685025baf00322e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2348114325376044481 : Int) * (207762992217336005002295 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-487851258308518313263535704579576427083895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH4) = N3.frac (-487851258308518313263535704579576427083895) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-487851258308518313263535704579576427083895 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35320965435664347427999732993942947590483391679 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH4)) = N3.frac (35320965435664347427999732993942947590483391679) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35320965435664347427999732993942947590483391679 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35320965435664347427999732993942947590483391679 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH4)) = q11EdgeS000G037082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F03AtanDown ^ 2) 3 2 q11EdgeS000G037082F03AtanH4 q11EdgeS000G037082F03AtanH3 q11EdgeS000G037082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46956bbf2a88b350 : q11EdgeS000G037082F03AtanH2 = N3.frac (4670396071759220366555044681738360922117976350517422586205010229308677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanH2_exact : hsum (-q11EdgeS000G037082F03AtanDown ^ 2) 2 4 = q11EdgeS000G037082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge8 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (-2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F03AtanH2 = N3.frac (4670396071759220366555044681738360922117976350517422586205010229308677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_46956bbf2a88b350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F03AtanH3 = N3.frac (35320965435664347427999732993942947590483391679) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5f55af7d985cc94e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2348114325376044481 : Int) * (35320965435664347427999732993942947590483391679 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-82937664925595574203136417558018417931784137546319229238049273599 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH3) = N3.frac (-82937664925595574203136417558018417931784137546319229238049273599) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-82937664925595574203136417558018417931784137546319229238049273599 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670396071759220366555044681738360922117976350517422586205010229308677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH3)) = N3.frac (4670396071759220366555044681738360922117976350517422586205010229308677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670396071759220366555044681738360922117976350517422586205010229308677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670396071759220366555044681738360922117976350517422586205010229308677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH3)) = q11EdgeS000G037082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F03AtanDown ^ 2) 2 3 q11EdgeS000G037082F03AtanH3 q11EdgeS000G037082F03AtanH2 q11EdgeS000G037082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c01404316413eb83 : q11EdgeS000G037082F03AtanH1 = N3.frac (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanH1_exact : hsum (-q11EdgeS000G037082F03AtanDown ^ 2) 1 5 = q11EdgeS000G037082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge8 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (-2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F03AtanH1 = N3.frac (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c01404316413eb83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F03AtanH2 = N3.frac (4670396071759220366555044681738360922117976350517422586205010229308677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_46956bbf2a88b350
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2348114325376044481 : Int) * (4670396071759220366555044681738360922117976350517422586205010229308677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-10966623921277829960408786097910732718521541719409716974247130164098380141778097431261637 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH2) = N3.frac (-10966623921277829960408786097910732718521541719409716974247130164098380141778097431261637) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-10966623921277829960408786097910732718521541719409716974247130164098380141778097431261637 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH2)) = N3.frac (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH2)) = q11EdgeS000G037082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F03AtanDown ^ 2) 1 4 q11EdgeS000G037082F03AtanH2 q11EdgeS000G037082F03AtanH1 q11EdgeS000G037082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e24f4cd8b5a04ac : q11EdgeS000G037082F03AtanH0 = N3.frac (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanH0_exact : hsum (-q11EdgeS000G037082F03AtanDown ^ 2) 0 6 = q11EdgeS000G037082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge8 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (-2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F03AtanH0 = N3.frac (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3e24f4cd8b5a04ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F03AtanH1 = N3.frac (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c01404316413eb83
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2348114325376044481 : Int) * (147037567917724436522543014345954075268184353126040363375822141557605301696524090380182736443 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-345261019596061836716259373847552402559251751000173228654575905274303266779893236608619600630520755785867721083 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH1) = N3.frac (-345261019596061836716259373847552402559251751000173228654575905274303266779893236608619600630520755785867721083) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-345261019596061836716259373847552402559251751000173228654575905274303266779893236608619600630520755785867721083 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH1)) = N3.frac (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F03AtanDown ^ 2)) * q11EdgeS000G037082F03AtanH1)) = q11EdgeS000G037082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F03AtanDown ^ 2) 0 5 q11EdgeS000G037082F03AtanH1 q11EdgeS000G037082F03AtanH0 q11EdgeS000G037082F03AtanH1_exact hBridge33
theorem q11EdgeS000G037082F03AtanP0_exact : (q11EdgeS000G037082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_55f0b8c68bcc6ba2 : q11EdgeS000G037082F03AtanP1 = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanP1_exact : (q11EdgeS000G037082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G037082F03AtanP1 = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_55f0b8c68bcc6ba2
  have hBridge2 : q11EdgeS000G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge10 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2348114325376044481 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03AtanP0 * (q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2348114325376044481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2348114325376044481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F03AtanP0 * (q11EdgeS000G037082F03AtanDown ^ 2)) = q11EdgeS000G037082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03AtanDown ^ 2) 0 q11EdgeS000G037082F03AtanP0 q11EdgeS000G037082F03AtanP1 q11EdgeS000G037082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_297a0125df977ea2 : q11EdgeS000G037082F03AtanP2 = N3.frac (5513640885036196490487990101690559361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanP2_exact : (q11EdgeS000G037082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G037082F03AtanP2 = N3.frac (5513640885036196490487990101690559361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_297a0125df977ea2
  have hBridge2 : q11EdgeS000G037082F03AtanP1 = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_55f0b8c68bcc6ba2
  have hBridge3 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge10 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2348114325376044481 : Int) * (2348114325376044481 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5513640885036196490487990101690559361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03AtanP1 * (q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (5513640885036196490487990101690559361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5513640885036196490487990101690559361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5513640885036196490487990101690559361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F03AtanP1 * (q11EdgeS000G037082F03AtanDown ^ 2)) = q11EdgeS000G037082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03AtanDown ^ 2) 1 q11EdgeS000G037082F03AtanP1 q11EdgeS000G037082F03AtanP2 q11EdgeS000G037082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a78b1f72fa7927c : q11EdgeS000G037082F03AtanP3 = N3.frac (12946659147132545347863392973717386827350309942506936641) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanP3_exact : (q11EdgeS000G037082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G037082F03AtanP3 = N3.frac (12946659147132545347863392973717386827350309942506936641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7a78b1f72fa7927c
  have hBridge2 : q11EdgeS000G037082F03AtanP2 = N3.frac (5513640885036196490487990101690559361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_297a0125df977ea2
  have hBridge3 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge10 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5513640885036196490487990101690559361 : Int) * (2348114325376044481 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (12946659147132545347863392973717386827350309942506936641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03AtanP2 * (q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (12946659147132545347863392973717386827350309942506936641) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12946659147132545347863392973717386827350309942506936641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (12946659147132545347863392973717386827350309942506936641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F03AtanP2 * (q11EdgeS000G037082F03AtanDown ^ 2)) = q11EdgeS000G037082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03AtanDown ^ 2) 2 q11EdgeS000G037082F03AtanP2 q11EdgeS000G037082F03AtanP3 q11EdgeS000G037082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53522bc89462505d : q11EdgeS000G037082F03AtanP4 = N3.frac (30400235809142732124697501838236398580568165939357648246118643153064728321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanP4_exact : (q11EdgeS000G037082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G037082F03AtanP4 = N3.frac (30400235809142732124697501838236398580568165939357648246118643153064728321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_53522bc89462505d
  have hBridge2 : q11EdgeS000G037082F03AtanP3 = N3.frac (12946659147132545347863392973717386827350309942506936641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7a78b1f72fa7927c
  have hBridge3 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge10 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12946659147132545347863392973717386827350309942506936641 : Int) * (2348114325376044481 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (30400235809142732124697501838236398580568165939357648246118643153064728321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03AtanP3 * (q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (30400235809142732124697501838236398580568165939357648246118643153064728321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30400235809142732124697501838236398580568165939357648246118643153064728321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (30400235809142732124697501838236398580568165939357648246118643153064728321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F03AtanP3 * (q11EdgeS000G037082F03AtanDown ^ 2)) = q11EdgeS000G037082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03AtanDown ^ 2) 3 q11EdgeS000G037082F03AtanP3 q11EdgeS000G037082F03AtanP4 q11EdgeS000G037082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ca0bc997bebb095 : q11EdgeS000G037082F03AtanP5 = N3.frac (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanP5_exact : (q11EdgeS000G037082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G037082F03AtanP5 = N3.frac (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5ca0bc997bebb095
  have hBridge2 : q11EdgeS000G037082F03AtanP4 = N3.frac (30400235809142732124697501838236398580568165939357648246118643153064728321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_53522bc89462505d
  have hBridge3 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge10 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30400235809142732124697501838236398580568165939357648246118643153064728321 : Int) * (2348114325376044481 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03AtanP4 * (q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F03AtanP4 * (q11EdgeS000G037082F03AtanDown ^ 2)) = q11EdgeS000G037082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03AtanDown ^ 2) 4 q11EdgeS000G037082F03AtanP4 q11EdgeS000G037082F03AtanP5 q11EdgeS000G037082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b47b8cbdc420f150 : q11EdgeS000G037082F03AtanP6 = N3.frac (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanP6_exact : (q11EdgeS000G037082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G037082F03AtanP6 = N3.frac (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b47b8cbdc420f150
  have hBridge2 : q11EdgeS000G037082F03AtanP5 = N3.frac (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5ca0bc997bebb095
  have hBridge3 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1532355809 : Int) * (1532355809 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2348114325376044481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F03AtanDown ^ 2) = (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanDown) := pow_two q11EdgeS000G037082F03AtanDown
  have hBridge10 : (q11EdgeS000G037082F03AtanDown ^ 2) = N3.frac (2348114325376044481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71383229198257856168766584114830619604197929540721667790809935945366701651691727645876446401 : Int) * (2348114325376044481 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F03AtanP5 * (q11EdgeS000G037082F03AtanDown ^ 2)) = N3.frac (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F03AtanP5 * (q11EdgeS000G037082F03AtanDown ^ 2)) = q11EdgeS000G037082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F03AtanDown ^ 2) 5 q11EdgeS000G037082F03AtanP5 q11EdgeS000G037082F03AtanP6 q11EdgeS000G037082F03AtanP5_exact hBridge19
def q11EdgeS000G037082F03AtanSeries : QI := ⟨((3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Rat) / (45045 * 2 ^ 481)), ((3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G037082F03AtanShifted : QI := ⟨((3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Rat) / (45045 * 2 ^ 481)), ((3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G037082F03AtanPositive : QI := ⟨((8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G037082F03AtanValue : QI := ⟨((857425243813 : Rat) / 549755813888), ((428712621907 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_8a128c9fb3671207 : q11EdgeS000G037082F03AtanSeries.lo = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ba6da7e6a767b5b : q11EdgeS000G037082F03AtanSeries.hi = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanSeries_exact : atser q11EdgeS000G037082F03AtanRatio = q11EdgeS000G037082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082F03AtanRatio q11EdgeS000G037082F03AtanDown q11EdgeS000G037082F03AtanUp q11EdgeS000G037082F03AtanH0 q11EdgeS000G037082F03AtanP6 q11EdgeS000G037082F03AtanSeries
    q11EdgeS000G037082F03AtanDown_exact q11EdgeS000G037082F03AtanUp_exact q11EdgeS000G037082F03AtanH0_exact q11EdgeS000G037082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F03AtanDown = N3.frac (1532355809) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G037082F03AtanUp = N3.frac (12258846473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082F03AtanH0 = N3.frac (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3e24f4cd8b5a04ac
  have hBridge7 : q11EdgeS000G037082F03AtanP6 = N3.frac (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b47b8cbdc420f150
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1532355809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1532355809 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1532355809 : Int) * (8332659589475208044031623214930206514650742540983544059220126957646448471283869201523549618508270400594004536723077 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (12768599326351890307755385613097557482294708938839554312553401553267032283191006658950802908220882062892979902419960865304293 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanH0) = N3.frac (12768599326351890307755385613097557482294708938839554312553401553267032283191006658950802908220882062892979902419960865304293) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1532355809 : Int) * (167615983072030806489633355368507701374847313241878254812907161875497508458557171846573269468869754401988362881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (256847325341672071751344570379094111862984566934234765833340497677621941851496718037707806214744912822290189011100325729 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanP6) = N3.frac (256847325341672071751344570379094111862984566934234765833340497677621941851496718037707806214744912822290189011100325729) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (256847325341672071751344570379094111862984566934234765833340497677621941851496718037707806214744912822290189011100325729 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (256847325341672071751344570379094111862984566934234765833340497677621941851496718037707806214744912822290189011100325729 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanP6) / (13 : Rat)) = N3.frac (256847325341672071751344570379094111862984566934234765833340497677621941851496718037707806214744912822290189011100325729) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12768599326351890307755385613097557482294708938839554312553401553267032283191006658950802908220882062892979902419960865304293 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (256847325341672071751344570379094111862984566934234765833340497677621941851496718037707806214744912822290189011100325729 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanH0) - ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanP6) / (13 : Rat))) = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12768599326351890307755385613097557482294708938839554312553401553267032283191006658950802908220882062892979902419960865304293 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (256847325341672071751344570379094111862984566934234765833340497677621941851496718037707806214744912822290189011100325729 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3135496285581717065655327516159019586152534085588127671516472613842433777309162532805467890164938891448798278711723834349836333819343141281290891241 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanH0) + ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanP6) / (13 : Rat))) = N3.frac (3135496285581717065655327516159019586152534085588127671516472613842433777309162532805467890164938891448798278711723834349836333819343141281290891241) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12258846473 : Int) * 137438953472 - (1532355809 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G037082F03AtanUp - q11EdgeS000G037082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3135496285581717065655327516159019586152534085588127671516472613842433777309162532805467890164938891448798278711723834349836333819343141281290891241 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanH0) + ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F03AtanUp - q11EdgeS000G037082F03AtanDown)) = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082F03AtanSeries.lo = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a128c9fb3671207
  have hBridge52 : q11EdgeS000G037082F03AtanSeries.hi = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2ba6da7e6a767b5b
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanH0) - ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanP6) / (13 : Rat))) = q11EdgeS000G037082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanH0) + ((q11EdgeS000G037082F03AtanDown * q11EdgeS000G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F03AtanUp - q11EdgeS000G037082F03AtanDown)) = q11EdgeS000G037082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc20da878fbf3c96 : q11EdgeS000G037082F03AtanShifted.lo = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bca434b8bae9390 : q11EdgeS000G037082F03AtanShifted.hi = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanShifted_exact : atanS q11EdgeS000G037082F03AtanReduced = q11EdgeS000G037082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082F03AtanReduced q11EdgeS000G037082F03AtanRatio q11EdgeS000G037082F03AtanIndex q11EdgeS000G037082F03AtanSeries q11EdgeS000G037082F03AtanShifted
    q11EdgeS000G037082F03AtanIndex_exact q11EdgeS000G037082F03AtanRatio_exact q11EdgeS000G037082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F03AtanSeries.lo = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8a128c9fb3671207
  have hBridge5 : q11EdgeS000G037082F03AtanSeries.hi = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2ba6da7e6a767b5b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082F03AtanSeries.lo) = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082F03AtanSeries.hi) = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082F03AtanShifted.lo = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc20da878fbf3c96
  have hBridge17 : q11EdgeS000G037082F03AtanShifted.hi = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4bca434b8bae9390
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082F03AtanSeries.lo) = q11EdgeS000G037082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082F03AtanSeries.hi) = q11EdgeS000G037082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8d3c08faf7a5b385 : q11EdgeS000G037082F03AtanPositive.lo = N3.frac (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_922441ca3976fcf9 : q11EdgeS000G037082F03AtanPositive.hi = N3.frac (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F03AtanPositive_exact : atanP q11EdgeS000G037082F03AtanMagnitude = q11EdgeS000G037082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082F03AtanMagnitude q11EdgeS000G037082F03AtanReduced q11EdgeS000G037082F03AtanShifted q11EdgeS000G037082F03AtanPositive
    q11EdgeS000G037082F03AtanReduced_exact q11EdgeS000G037082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F03AtanMagnitude = N3.frac (7386465858669690939381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (7386465858669690939381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7304111521844690939380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082F03AtanShifted.lo = N3.frac (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc20da878fbf3c96
  have hBridge24 : q11EdgeS000G037082F03AtanShifted.hi = N3.frac (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4bca434b8bae9390
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (3135496285837501833904511987915224984014371306290938414423974504665712886856755476032561714041722296756622339732696863926041489952281157924735791081 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F03AtanShifted.hi) = N3.frac (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (3135496285581717065655325736207054968365076848770254944394277403359384923062235307755818984244881860576542277396626766167590475348333294356033589271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F03AtanShifted.lo) = N3.frac (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082F03AtanPositive.lo = N3.frac (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d3c08faf7a5b385
  have hBridge46 : q11EdgeS000G037082F03AtanPositive.hi = N3.frac (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_922441ca3976fcf9
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F03AtanShifted.hi) = q11EdgeS000G037082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F03AtanShifted.lo) = q11EdgeS000G037082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082F03AtanValue_exact : atanI q11EdgeS000G037082F03AtanArgument = q11EdgeS000G037082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082F03AtanArgument q11EdgeS000G037082F03AtanMagnitude q11EdgeS000G037082F03AtanPositive q11EdgeS000G037082F03AtanValue
    q11EdgeS000G037082F03AtanMagnitude_exact q11EdgeS000G037082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F03AtanArgument = N3.frac (7386465858669690939381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (7386465858669690939381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7386465858669690939381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F03AtanPositive.lo = N3.frac (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8d3c08faf7a5b385
  have hBridge10 : q11EdgeS000G037082F03AtanPositive.hi = N3.frac (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_922441ca3976fcf9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714850487626 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318825874008614826621747877024675595382346378338106995882002559986432917106437413839835603317719035337854350272086466291534831785066730172807737393967892858404864 rfl
  have hInt13 : (8366253558338787011534279645185375087489788763773925968396954213735589083219480450172992268965294607018034448509743188722795301652266766553839037127613632526294139 : Int) * 1099511627776 < ((1714850487626 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5045369509024522306502948748342800915331063172761427057556211751473103443639425255468605116763419416844701958945891489653497443013270855719749062606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G037082F03AtanPositive.lo) = N3.frac (1714850487626) 1099511627776 := root129_rdn_cert (1714850487626 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714850487628 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 318825903498628141456315005195516765172941394955494489233441956257924090957719809130143092339233473801509369369757269438675936497077007804583643411404597911093247 rfl
  have hInt17 : (8366253558343665718841244097665653268876262132031086445700538372340587942981653672156710977567211947482879570779583811742345530834082590620992142719477940084663173 : Int) * 1099511627776 ≤ (1714850487628 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5045369479534508991668381620171959745540468156144039564204772355201612269788142860178297627741904978381046939848220686506356338301260578087973156588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G037082F03AtanPositive.hi) = N3.frac (1714850487628) 1099511627776 := root129_rup_cert (1714850487628 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082F03AtanValue.lo = N3.frac (857425243813) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G037082F03AtanValue.hi = N3.frac (428712621907) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714850487626 : Int) * 549755813888 = (857425243813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082F03AtanPositive.lo) = q11EdgeS000G037082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714850487628 : Int) * 274877906944 = (428712621907 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082F03AtanPositive.hi) = q11EdgeS000G037082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082F03 : EV := ⟨⟨((5148863564531 : Rat) / 1099511627776), ((2574431782269 : Rat) / 549755813888)⟩, ⟨((3904894901057 : Rat) / 2199023255552), ((3904894901059 : Rat) / 2199023255552)⟩, ⟨((857425243813 : Rat) / 549755813888), ((428712621907 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G037082F03AtU_exact : edge q11EdgeS000G037082F03U q11EdgeS000G037082Y = q11EdgeS000G037082F03 := by
  refine q11Edge082_exact q11EdgeS000G037082F03U q11EdgeS000G037082Y q11EdgeS000G037082F03LogArgument q11EdgeS000G037082F03AtanArgument q11EdgeS000G037082F03LogValue q11EdgeS000G037082F03AtanValue q11EdgeS000G037082F03
    q11EdgeS000G037082F03LogArgument_exact q11EdgeS000G037082F03AtanArgument_exact q11EdgeS000G037082F03LogValue_exact q11EdgeS000G037082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F03U = N3.frac (7386465858669690939381) (1251034646447456845000) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (1251034646447456845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251034646447456844999 rfl
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (7386465858669690939381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7386465858669690939381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082F03LogValue.lo = N3.frac (3904894901057) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082F03LogValue.hi = N3.frac (3904894901059) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904894901057 : Int) * (2199023255552 : Int) = (3904894901057 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.lo) = N3.frac (3904894901057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904894901059 : Int) * (2199023255552 : Int) = (3904894901059 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.hi) = N3.frac (3904894901059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082F03AtanValue.lo = N3.frac (857425243813) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G037082F03AtanValue.hi = N3.frac (428712621907) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904894901057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705871645505 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705871645505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7386465858669690939381 : Int) * (1705871645505 : Int) * (550210856207846372520585330688000 : Int) = (2520072533759073690606331135226481 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.lo) - (1 : Rat))) = N3.frac (2520072533759073690606331135226481) (550210856207846372520585330688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (857425243813 : Int) * (2149261157061899892658536448 : Int) = (220664647910104841605390625 : Int) * 250206929289491369 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.lo) = N3.frac (220664647910104841605390625) (2149261157061899892658536448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550210856207846372520585330688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149261157061899892658536448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13419776980679179817575251968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2520072533759073690606331135226481 : Int) * 2149261157061899892658536448 + (220664647910104841605390625 : Int) * 550210856207846372520585330688000) * (13419776980679179817575251968000 : Int) = (62842992283513671464812466712841 : Int) * 550210856207846372520585330688000 * 2149261157061899892658536448 := rfl
  have hBridge57 : ((q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.lo)) = N3.frac (62842992283513671464812466712841) (13419776980679179817575251968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904894901059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705871645507 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705871645507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7386465858669690939381 : Int) * (1705871645507 : Int) * (2751054281039231862602926653440000 : Int) = (12600362668810141384748995058011167 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.hi) - (1 : Rat))) = N3.frac (12600362668810141384748995058011167) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074630578530949946329268224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (428712621907 : Int) * (1074630578530949946329268224 : Int) = (110332323955181099453984375 : Int) * 250206929289491369 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.hi) = N3.frac (110332323955181099453984375) (1074630578530949946329268224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074630578530949946329268224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12600362668810141384748995058011167 : Int) * 1074630578530949946329268224 + (110332323955181099453984375 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (12882813418135404999351195058011167 : Int) * 2751054281039231862602926653440000 * 1074630578530949946329268224 := rfl
  have hBridge77 : ((q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.hi)) = N3.frac (12882813418135404999351195058011167) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13419776980679179817575251968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5148863564531 : Int) * 13419776980679179817575251968000 ≤ (62842992283513671464812466712841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9861688168011412726671124463616 rfl
  have hInt80 : (62842992283513671464812466712841 : Int) * 1099511627776 < ((5148863564531 : Int)+1) * 13419776980679179817575251968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3558088812667767090904127504383 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.lo))) = N3.frac (5148863564531) 1099511627776 := root129_rdn_cert (5148863564531 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5148863564538 : Int)-1) * 2751054281039231862602926653440000 < (12882813418135404999351195058011167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2120528791509946245302104298094591 rfl
  have hInt84 : (12882813418135404999351195058011167 : Int) * 1099511627776 ≤ (5148863564538 : Int) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630525489529285617300822355345408 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.hi))) = N3.frac (5148863564538) 1099511627776 := root129_rup_cert (5148863564538 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082F03.g.lo = N3.frac (5148863564531) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5148863564531 : Int) * 1099511627776 = (5148863564531 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.lo))) = q11EdgeS000G037082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082F03.g.hi = N3.frac (2574431782269) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5148863564538 : Int) * 549755813888 = (2574431782269 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F03AtanValue.hi))) = q11EdgeS000G037082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082F03.l.lo = N3.frac (3904894901057) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904894901057 : Int) * 2199023255552 = (3904894901057 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.lo) = q11EdgeS000G037082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082F03.l.hi = N3.frac (3904894901059) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904894901059 : Int) * 2199023255552 = (3904894901059 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F03LogValue.hi) = q11EdgeS000G037082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082F03.a.lo = N3.frac (857425243813) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857425243813 : Int) * 549755813888 = (857425243813 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G037082F03AtanValue.lo = q11EdgeS000G037082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082F03.a.hi = N3.frac (428712621907) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428712621907 : Int) * 274877906944 = (428712621907 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G037082F03AtanValue.hi = q11EdgeS000G037082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082F03_exact : edge (q11EdgeS000G037082X + frequencyEdge 3) q11EdgeS000G037082Y = q11EdgeS000G037082F03 := by
  rw [q11EdgeS000G037082F03U_exact]
  exact q11EdgeS000G037082F03AtU_exact

end Li2Lean.P0.Q11Data
end
