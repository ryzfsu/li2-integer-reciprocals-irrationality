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
def q11EdgeS004G004082F02U : Rat := ((1590837785247856427749 : Rat) / 337007526277920005000)
def q11EdgeS004G004082F02LogArgument : Rat := ((2570927333520442559291802450706495257207001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082F02AtanArgument : Rat := ((1590837785247856427749 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082F02U_exact : q11EdgeS004G004082X + frequencyEdge 2 = q11EdgeS004G004082F02U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 2 + (5 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (1590837785247856427749 : Int) * 337007526277920005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G004082X + frequencyEdge 2) = N3.frac (1590837785247856427749) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082F02U = N3.frac (1590837785247856427749) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1590837785247856427749 : Int) * 337007526277920005000 = (1590837785247856427749 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X + frequencyEdge 2) = q11EdgeS004G004082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082F02LogArgument_exact : q11EdgeS004G004082F02U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082F02LogArgument := by
  have hBridge1 : q11EdgeS004G004082F02U = N3.frac (1590837785247856427749) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1590837785247856427749 : Int) * (1590837785247856427749 : Int) * (113574072767962942699154789179200025000000 : Int) = (2530764858972304966097896200706495257207001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082F02U * q11EdgeS004G004082F02U) = N3.frac (2530764858972304966097896200706495257207001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02U ^ 2) = (q11EdgeS004G004082F02U * q11EdgeS004G004082F02U) := pow_two q11EdgeS004G004082F02U
  have hBridge8 : (q11EdgeS004G004082F02U ^ 2) = N3.frac (2530764858972304966097896200706495257207001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt10 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40081154947500000 : Int) * (40081154947500000 : Int) * (4542962910718517707966191567168001 : Int) = (1606498981925503727756250000000000 : Int) * 67401505255584001 * 67401505255584001 := rfl
  have hBridge14 : (q11EdgeS004G004082Y * q11EdgeS004G004082Y) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G004082Y ^ 2) = (q11EdgeS004G004082Y * q11EdgeS004G004082Y) := pow_two q11EdgeS004G004082Y
  have hBridge16 : (q11EdgeS004G004082Y ^ 2) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := hBridge15.trans hBridge14
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2530764858972304966097896200706495257207001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (2570927333520442559291802450706495257207001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082F02U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (2570927333520442559291802450706495257207001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082F02LogArgument = N3.frac (2570927333520442559291802450706495257207001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2570927333520442559291802450706495257207001 : Int) * 113574072767962942699154789179200025000000 = (2570927333520442559291802450706495257207001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082F02U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082F02AtanArgument_exact : q11EdgeS004G004082F02U / q11EdgeS004G004082Y = q11EdgeS004G004082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G004082F02U = N3.frac (1590837785247856427749) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1590837785247856427749 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (1590837785247856427749 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082F02U / q11EdgeS004G004082Y) = N3.frac (1590837785247856427749) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082F02AtanArgument = N3.frac (1590837785247856427749) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590837785247856427749 : Int) * 200405774737500000000 = (1590837785247856427749 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082F02U / q11EdgeS004G004082Y) = q11EdgeS004G004082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082F02LogK : Int := 5
def q11EdgeS004G004082F02LogDown : Rat := ((777786587995 : Rat) / 1099511627776)
def q11EdgeS004G004082F02LogUp : Rat := ((194446646999 : Rat) / 274877906944)
def q11EdgeS004G004082F02LogY : Rat := ((-321725039781 : Rat) / 1877298215771)
theorem q11EdgeS004G004082F02LogK_exact : logRed q11EdgeS004G004082F02LogArgument = q11EdgeS004G004082F02LogK := by
  have hBridge1 : q11EdgeS004G004082F02LogArgument = N3.frac (2570927333520442559291802450706495257207001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18634520822004656724474895622494541793001 : Int) * 2570927333520442559291802450706495257207001 + (-421821616155527362769058055251584655093678 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082F02LogArgument.num = (2570927333520442559291802450706495257207001 : Int) ∧ q11EdgeS004G004082F02LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (18634520822004656724474895622494541793001) (-421821616155527362769058055251584655093678) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2570927333520442559291802450706495257207001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2570927333520442559291802450706495257207001 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2570927333520442559291802450706495257207001 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1817185164287407083186476626867200400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2570927333520442559291802450706495257207001 : Int) * 1 * (1817185164287407083186476626867200400000000 : Int) = (2570927333520442559291802450706495257207001 : Int) * 113574072767962942699154789179200025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082F02LogArgument / pow2z (4 : Int)) = N3.frac (2570927333520442559291802450706495257207001) (1817185164287407083186476626867200400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1817185164287407083186476626867200400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1817185164287407083186476626867200399999999 rfl
  have hInt41 : (4 : Int) * 1817185164287407083186476626867200400000000 < (2570927333520442559291802450706495257207001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444041343411699345129500844650684171621002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G004082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G004082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2570927333520442559291802450706495257207001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G004082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G004082F02LogDown_exact : rdn (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK) = q11EdgeS004G004082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogArgument = N3.frac (2570927333520442559291802450706495257207001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634370328574814166372953253734400800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2570927333520442559291802450706495257207001 : Int) * 1 * (3634370328574814166372953253734400800000000 : Int) = (2570927333520442559291802450706495257207001 : Int) * 113574072767962942699154789179200025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK) = N3.frac (2570927333520442559291802450706495257207001) (3634370328574814166372953253734400800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3634370328574814166372953253734400800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (777786587995 : Int) * 3634370328574814166372953253734400800000000 ≤ (2570927333520442559291802450706495257207001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401285384427530475611511279895068893259776 rfl
  have hInt18 : (2570927333520442559291802450706495257207001 : Int) * 1099511627776 < ((777786587995 : Int)+1) * 3634370328574814166372953253734400800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3233084944147283690761441973839331906740223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK)) = N3.frac (777786587995) 1099511627776 := root129_rdn_cert (777786587995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F02LogDown = N3.frac (777786587995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (777786587995 : Int) * 1099511627776 = (777786587995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK)) = q11EdgeS004G004082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F02LogUp_exact : rup (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK) = q11EdgeS004G004082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogArgument = N3.frac (2570927333520442559291802450706495257207001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634370328574814166372953253734400800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2570927333520442559291802450706495257207001 : Int) * 1 * (3634370328574814166372953253734400800000000 : Int) = (2570927333520442559291802450706495257207001 : Int) * 113574072767962942699154789179200025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK) = N3.frac (2570927333520442559291802450706495257207001) (3634370328574814166372953253734400800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3634370328574814166372953253734400800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((777786587996 : Int)-1) * 3634370328574814166372953253734400800000000 < (2570927333520442559291802450706495257207001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401285384427530475611511279895068893259775 rfl
  have hInt18 : (2570927333520442559291802450706495257207001 : Int) * 1099511627776 ≤ (777786587996 : Int) * 3634370328574814166372953253734400800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3233084944147283690761441973839331906740224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK)) = N3.frac (777786587996) 1099511627776 := root129_rup_cert (777786587996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F02LogUp = N3.frac (194446646999) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (777786587996 : Int) * 274877906944 = (194446646999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082F02LogArgument / pow2z q11EdgeS004G004082F02LogK)) = q11EdgeS004G004082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F02LogY_exact : logCoordinate q11EdgeS004G004082F02LogDown = q11EdgeS004G004082F02LogY := by
  have hBridge1 : q11EdgeS004G004082F02LogDown = N3.frac (777786587995) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((777786587995 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321725039781 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082F02LogDown - (1 : Rat)) = N3.frac (-321725039781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((777786587995 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1877298215771 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082F02LogDown + (1 : Rat)) = N3.frac (1877298215771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-321725039781 : Int) * 1099511627776 * (1877298215771 : Int) = (-321725039781 : Int) * 1099511627776 * (1877298215771 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082F02LogDown - (1 : Rat)) / (q11EdgeS004G004082F02LogDown + (1 : Rat))) = N3.frac (-321725039781) (1877298215771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082F02LogDown = ((q11EdgeS004G004082F02LogDown - (1 : Rat)) / (q11EdgeS004G004082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082F02LogDown = N3.frac (-321725039781) (1877298215771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt23 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-321725039781 : Int) * 1877298215771 = (-321725039781 : Int) * 1877298215771 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082F02LogDown = q11EdgeS004G004082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082F02LogH0 : Rat := ((211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092 : Rat) / 209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385)
def q11EdgeS004G004082F02LogH1 : Rat := ((60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561 : Rat) / 178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955)
def q11EdgeS004G004082F02LogH2 : Rat := ((3442830447095814496738137592733381486835906820420325300770805228097611231072 : Rat) / 16852344706762734468394475028111147989014353373056478304091121629454583776585)
def q11EdgeS004G004082F02LogH3 : Rat := ((139819538560503303762574314840478214229916793198791 : Rat) / 956365266065539291808904583295667035872878110311037)
def q11EdgeS004G004082F02LogH4 : Rat := ((39698297511305555097120500 : Rat) / 348900610502761027239319659)
def q11EdgeS004G004082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F02LogP1 : Rat := ((103507001222086032527961 : Rat) / 3524248590936980073124441)
def q11EdgeS004G004082F02LogP2 : Rat := ((10713699301988919431237589353932551360246817521 : Rat) / 12420328130721289504011747835008662803543871562481)
def q11EdgeS004G004082F02LogP3 : Rat := ((1108942886744029357234332814123710908273571541517966513574236697204681 : Rat) / 43772323913669440177647987086002981789647671098847995595041874362219698121)
def q11EdgeS004G004082F02LogP4 : Rat := ((114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441 : Rat) / 154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361)
def q11EdgeS004G004082F02LogP5 : Rat := ((11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801 : Rat) / 543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201)
def q11EdgeS004G004082F02LogP6 : Rat := ((1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761 : Rat) / 1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641)
theorem q11EdgeS004G004082F02LogH6_exact : hsum (q11EdgeS004G004082F02LogY ^ 2) 6 0 = q11EdgeS004G004082F02LogH6 := by
  have hBridge1 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt2 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge6 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge8 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082F02LogH5_exact : hsum (q11EdgeS004G004082F02LogY ^ 2) 5 1 = q11EdgeS004G004082F02LogH5 := by
  have hBridge1 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt2 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge6 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge8 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103507001222086032527961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3524248590936980073124441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH6)) = q11EdgeS004G004082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 5 0 q11EdgeS004G004082F02LogH6 q11EdgeS004G004082F02LogH5 q11EdgeS004G004082F02LogH6_exact hBridge32
theorem q11EdgeS004G004082F02LogH4_exact : hsum (q11EdgeS004G004082F02LogY ^ 2) 4 2 = q11EdgeS004G004082F02LogH4 := by
  have hBridge1 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt2 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge6 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge8 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogH4 = N3.frac (39698297511305555097120500) (348900610502761027239319659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38766734500306780804368851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103507001222086032527961 : Int) * (1 : Int) * (38766734500306780804368851 : Int) = (103507001222086032527961 : Int) * 3524248590936980073124441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH5) = N3.frac (103507001222086032527961) (38766734500306780804368851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38766734500306780804368851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348900610502761027239319659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38766734500306780804368851 + (103507001222086032527961 : Int) * 9) * (348900610502761027239319659 : Int) = (39698297511305555097120500 : Int) * 9 * 38766734500306780804368851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH5)) = N3.frac (39698297511305555097120500) (348900610502761027239319659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348900610502761027239319659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348900610502761027239319659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39698297511305555097120500 : Int) * 348900610502761027239319659 = (39698297511305555097120500 : Int) * 348900610502761027239319659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH5)) = q11EdgeS004G004082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 4 1 q11EdgeS004G004082F02LogH5 q11EdgeS004G004082F02LogH4 q11EdgeS004G004082F02LogH5_exact hBridge32
theorem q11EdgeS004G004082F02LogH3_exact : hsum (q11EdgeS004G004082F02LogY ^ 2) 3 3 = q11EdgeS004G004082F02LogH3 := by
  have hBridge1 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt2 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge6 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge8 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogH3 = N3.frac (139819538560503303762574314840478214229916793198791) (956365266065539291808904583295667035872878110311037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F02LogH4 = N3.frac (39698297511305555097120500) (348900610502761027239319659) := rfl
  have hInt19 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348900610502761027239319659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136623609437934184544129226185095290838982587187291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103507001222086032527961 : Int) * (39698297511305555097120500 : Int) * (136623609437934184544129226185095290838982587187291 : Int) = (456561303224159888349298379340417627276315144500 : Int) * 3524248590936980073124441 * 348900610502761027239319659 := rfl
  have hBridge23 : ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH4) = N3.frac (456561303224159888349298379340417627276315144500) (136623609437934184544129226185095290838982587187291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136623609437934184544129226185095290838982587187291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (956365266065539291808904583295667035872878110311037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136623609437934184544129226185095290838982587187291 + (456561303224159888349298379340417627276315144500 : Int) * 7) * (956365266065539291808904583295667035872878110311037 : Int) = (139819538560503303762574314840478214229916793198791 : Int) * 7 * 136623609437934184544129226185095290838982587187291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH4)) = N3.frac (139819538560503303762574314840478214229916793198791) (956365266065539291808904583295667035872878110311037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (956365266065539291808904583295667035872878110311037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956365266065539291808904583295667035872878110311037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139819538560503303762574314840478214229916793198791 : Int) * 956365266065539291808904583295667035872878110311037 = (139819538560503303762574314840478214229916793198791 : Int) * 956365266065539291808904583295667035872878110311037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH4)) = q11EdgeS004G004082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 3 2 q11EdgeS004G004082F02LogH4 q11EdgeS004G004082F02LogH3 q11EdgeS004G004082F02LogH4_exact hBridge32
theorem q11EdgeS004G004082F02LogH2_exact : hsum (q11EdgeS004G004082F02LogY ^ 2) 2 4 = q11EdgeS004G004082F02LogH2 := by
  have hBridge1 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt2 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge6 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge8 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogH2 = N3.frac (3442830447095814496738137592733381486835906820420325300770805228097611231072) (16852344706762734468394475028111147989014353373056478304091121629454583776585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F02LogH3 = N3.frac (139819538560503303762574314840478214229916793198791) (956365266065539291808904583295667035872878110311037) := rfl
  have hInt19 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (956365266065539291808904583295667035872878110311037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3370468941352546893678895005622229597802870674611295660818224325890916755317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103507001222086032527961 : Int) * (139819538560503303762574314840478214229916793198791 : Int) * (3370468941352546893678895005622229597802870674611295660818224325890916755317 : Int) = (14472301148653520611848517422230377806607229161805927990516180441338895151 : Int) * 3524248590936980073124441 * 956365266065539291808904583295667035872878110311037 := rfl
  have hBridge23 : ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH3) = N3.frac (14472301148653520611848517422230377806607229161805927990516180441338895151) (3370468941352546893678895005622229597802870674611295660818224325890916755317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3370468941352546893678895005622229597802870674611295660818224325890916755317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16852344706762734468394475028111147989014353373056478304091121629454583776585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3370468941352546893678895005622229597802870674611295660818224325890916755317 + (14472301148653520611848517422230377806607229161805927990516180441338895151 : Int) * 5) * (16852344706762734468394475028111147989014353373056478304091121629454583776585 : Int) = (3442830447095814496738137592733381486835906820420325300770805228097611231072 : Int) * 5 * 3370468941352546893678895005622229597802870674611295660818224325890916755317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH3)) = N3.frac (3442830447095814496738137592733381486835906820420325300770805228097611231072) (16852344706762734468394475028111147989014353373056478304091121629454583776585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16852344706762734468394475028111147989014353373056478304091121629454583776585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16852344706762734468394475028111147989014353373056478304091121629454583776585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3442830447095814496738137592733381486835906820420325300770805228097611231072 : Int) * 16852344706762734468394475028111147989014353373056478304091121629454583776585 = (3442830447095814496738137592733381486835906820420325300770805228097611231072 : Int) * 16852344706762734468394475028111147989014353373056478304091121629454583776585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH3)) = q11EdgeS004G004082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 2 3 q11EdgeS004G004082F02LogH3 q11EdgeS004G004082F02LogH2 q11EdgeS004G004082F02LogH3_exact hBridge32
theorem q11EdgeS004G004082F02LogH1_exact : hsum (q11EdgeS004G004082F02LogY ^ 2) 1 5 = q11EdgeS004G004082F02LogH1 := by
  have hBridge1 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt2 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge6 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge8 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogH1 = N3.frac (60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561) (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F02LogH2 = N3.frac (3442830447095814496738137592733381486835906820420325300770805228097611231072) (16852344706762734468394475028111147989014353373056478304091121629454583776585) := rfl
  have hInt19 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16852344706762734468394475028111147989014353373056478304091121629454583776585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59391852086792841590444461345141056508182907726589689041993917056710555903324199389010186850447013985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103507001222086032527961 : Int) * (3442830447095814496738137592733381486835906820420325300770805228097611231072 : Int) * (59391852086792841590444461345141056508182907726589689041993917056710555903324199389010186850447013985 : Int) = (356357055294981472871664475616994948843858284047909035367467856528834714465489221091058509472004192 : Int) * 3524248590936980073124441 * 16852344706762734468394475028111147989014353373056478304091121629454583776585 := rfl
  have hBridge23 : ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH2) = N3.frac (356357055294981472871664475616994948843858284047909035367467856528834714465489221091058509472004192) (59391852086792841590444461345141056508182907726589689041993917056710555903324199389010186850447013985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59391852086792841590444461345141056508182907726589689041993917056710555903324199389010186850447013985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59391852086792841590444461345141056508182907726589689041993917056710555903324199389010186850447013985 + (356357055294981472871664475616994948843858284047909035367467856528834714465489221091058509472004192 : Int) * 3) * (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 : Int) = (60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561 : Int) * 3 * 59391852086792841590444461345141056508182907726589689041993917056710555903324199389010186850447013985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH2)) = N3.frac (60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561) (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561 : Int) * 178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 = (60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561 : Int) * 178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH2)) = q11EdgeS004G004082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 1 4 q11EdgeS004G004082F02LogH2 q11EdgeS004G004082F02LogH1 q11EdgeS004G004082F02LogH2_exact hBridge32
theorem q11EdgeS004G004082F02LogH0_exact : hsum (q11EdgeS004G004082F02LogY ^ 2) 0 6 = q11EdgeS004G004082F02LogH0 := by
  have hBridge1 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt2 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge6 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge8 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F02LogH0 = N3.frac (211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092) (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F02LogH1 = N3.frac (60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561) (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955) := rfl
  have hInt19 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103507001222086032527961 : Int) * (60460923252677786009059454771992041354714482578733416148096320626297060046720667052283362378863026561 : Int) * (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) = (2086042952334456472427418454949393979339563101305192119498288974016186581737375528174570239797925419014266695449999439390707 : Int) * 3524248590936980073124441 * 178175556260378524771333384035423169524548723179769067125981751170131667709972598167030560551341041955 := rfl
  have hBridge23 : ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH1) = N3.frac (2086042952334456472427418454949393979339563101305192119498288974016186581737375528174570239797925419014266695449999439390707) (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 + (2086042952334456472427418454949393979339563101305192119498288974016186581737375528174570239797925419014266695449999439390707 : Int) * 1) * (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) = (211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092 : Int) * 1 * 209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH1)) = N3.frac (211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092) (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092 : Int) * 209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 = (211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092 : Int) * 209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F02LogY ^ 2) * q11EdgeS004G004082F02LogH1)) = q11EdgeS004G004082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 0 5 q11EdgeS004G004082F02LogH1 q11EdgeS004G004082F02LogH0 q11EdgeS004G004082F02LogH1_exact hBridge32
theorem q11EdgeS004G004082F02LogP0_exact : (q11EdgeS004G004082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F02LogP0 := by
  have hBridge1 : q11EdgeS004G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082F02LogP1_exact : (q11EdgeS004G004082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F02LogP1 := by
  have hBridge1 : q11EdgeS004G004082F02LogP1 = N3.frac (103507001222086032527961) (3524248590936980073124441) := rfl
  have hBridge2 : q11EdgeS004G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt4 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge8 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge10 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (103507001222086032527961 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1 * 3524248590936980073124441 := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogP0 * (q11EdgeS004G004082F02LogY ^ 2)) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103507001222086032527961 : Int) * 3524248590936980073124441 = (103507001222086032527961 : Int) * 3524248590936980073124441 := rfl
  have hBridge19 : (q11EdgeS004G004082F02LogP0 * (q11EdgeS004G004082F02LogY ^ 2)) = q11EdgeS004G004082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 0 q11EdgeS004G004082F02LogP0 q11EdgeS004G004082F02LogP1 q11EdgeS004G004082F02LogP0_exact hBridge19
theorem q11EdgeS004G004082F02LogP2_exact : (q11EdgeS004G004082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F02LogP2 := by
  have hBridge1 : q11EdgeS004G004082F02LogP2 = N3.frac (10713699301988919431237589353932551360246817521) (12420328130721289504011747835008662803543871562481) := rfl
  have hBridge2 : q11EdgeS004G004082F02LogP1 = N3.frac (103507001222086032527961) (3524248590936980073124441) := rfl
  have hBridge3 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt4 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge8 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge10 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge9.trans hBridge8
  have hInt11 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12420328130721289504011747835008662803543871562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103507001222086032527961 : Int) * (103507001222086032527961 : Int) * (12420328130721289504011747835008662803543871562481 : Int) = (10713699301988919431237589353932551360246817521 : Int) * 3524248590936980073124441 * 3524248590936980073124441 := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogP1 * (q11EdgeS004G004082F02LogY ^ 2)) = N3.frac (10713699301988919431237589353932551360246817521) (12420328130721289504011747835008662803543871562481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12420328130721289504011747835008662803543871562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12420328130721289504011747835008662803543871562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10713699301988919431237589353932551360246817521 : Int) * 12420328130721289504011747835008662803543871562481 = (10713699301988919431237589353932551360246817521 : Int) * 12420328130721289504011747835008662803543871562481 := rfl
  have hBridge19 : (q11EdgeS004G004082F02LogP1 * (q11EdgeS004G004082F02LogY ^ 2)) = q11EdgeS004G004082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 1 q11EdgeS004G004082F02LogP1 q11EdgeS004G004082F02LogP2 q11EdgeS004G004082F02LogP1_exact hBridge19
theorem q11EdgeS004G004082F02LogP3_exact : (q11EdgeS004G004082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F02LogP3 := by
  have hBridge1 : q11EdgeS004G004082F02LogP3 = N3.frac (1108942886744029357234332814123710908273571541517966513574236697204681) (43772323913669440177647987086002981789647671098847995595041874362219698121) := rfl
  have hBridge2 : q11EdgeS004G004082F02LogP2 = N3.frac (10713699301988919431237589353932551360246817521) (12420328130721289504011747835008662803543871562481) := rfl
  have hBridge3 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt4 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge8 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge10 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge9.trans hBridge8
  have hInt11 : (12420328130721289504011747835008662803543871562481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43772323913669440177647987086002981789647671098847995595041874362219698121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10713699301988919431237589353932551360246817521 : Int) * (103507001222086032527961 : Int) * (43772323913669440177647987086002981789647671098847995595041874362219698121 : Int) = (1108942886744029357234332814123710908273571541517966513574236697204681 : Int) * 12420328130721289504011747835008662803543871562481 * 3524248590936980073124441 := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogP2 * (q11EdgeS004G004082F02LogY ^ 2)) = N3.frac (1108942886744029357234332814123710908273571541517966513574236697204681) (43772323913669440177647987086002981789647671098847995595041874362219698121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43772323913669440177647987086002981789647671098847995595041874362219698121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43772323913669440177647987086002981789647671098847995595041874362219698121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1108942886744029357234332814123710908273571541517966513574236697204681 : Int) * 43772323913669440177647987086002981789647671098847995595041874362219698121 = (1108942886744029357234332814123710908273571541517966513574236697204681 : Int) * 43772323913669440177647987086002981789647671098847995595041874362219698121 := rfl
  have hBridge19 : (q11EdgeS004G004082F02LogP2 * (q11EdgeS004G004082F02LogY ^ 2)) = q11EdgeS004G004082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 2 q11EdgeS004G004082F02LogP2 q11EdgeS004G004082F02LogP3 q11EdgeS004G004082F02LogP2_exact hBridge19
theorem q11EdgeS004G004082F02LogP4_exact : (q11EdgeS004G004082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F02LogP4 := by
  have hBridge1 : q11EdgeS004G004082F02LogP4 = N3.frac (114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441) (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361) := rfl
  have hBridge2 : q11EdgeS004G004082F02LogP3 = N3.frac (1108942886744029357234332814123710908273571541517966513574236697204681) (43772323913669440177647987086002981789647671098847995595041874362219698121) := rfl
  have hBridge3 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt4 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge8 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge10 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge9.trans hBridge8
  have hInt11 : (43772323913669440177647987086002981789647671098847995595041874362219698121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1108942886744029357234332814123710908273571541517966513574236697204681 : Int) * (103507001222086032527961 : Int) * (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 : Int) = (114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441 : Int) * 43772323913669440177647987086002981789647671098847995595041874362219698121 * 3524248590936980073124441 := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogP3 * (q11EdgeS004G004082F02LogY ^ 2)) = N3.frac (114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441) (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441 : Int) * 154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 = (114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441 : Int) * 154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 := rfl
  have hBridge19 : (q11EdgeS004G004082F02LogP3 * (q11EdgeS004G004082F02LogY ^ 2)) = q11EdgeS004G004082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 3 q11EdgeS004G004082F02LogP3 q11EdgeS004G004082F02LogP4 q11EdgeS004G004082F02LogP3_exact hBridge19
theorem q11EdgeS004G004082F02LogP5_exact : (q11EdgeS004G004082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F02LogP5 := by
  have hBridge1 : q11EdgeS004G004082F02LogP5 = N3.frac (11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801) (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201) := rfl
  have hBridge2 : q11EdgeS004G004082F02LogP4 = N3.frac (114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441) (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361) := rfl
  have hBridge3 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt4 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge8 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge10 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge9.trans hBridge8
  have hInt11 : (154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114783352733437859440368918893783711437307577432633710405366575731745097455821676008672585441 : Int) * (103507001222086032527961 : Int) * (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 : Int) = (11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801 : Int) * 154264550874786601533621977519846900021254305783349841667516667679767677670971946464961524286875361 * 3524248590936980073124441 := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogP4 * (q11EdgeS004G004082F02LogY ^ 2)) = N3.frac (11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801) (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801 : Int) * 543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 = (11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801 : Int) * 543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 := rfl
  have hBridge19 : (q11EdgeS004G004082F02LogP4 * (q11EdgeS004G004082F02LogY ^ 2)) = q11EdgeS004G004082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 4 q11EdgeS004G004082F02LogP4 q11EdgeS004G004082F02LogP5 q11EdgeS004G004082F02LogP4_exact hBridge19
theorem q11EdgeS004G004082F02LogP6_exact : (q11EdgeS004G004082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F02LogP6 := by
  have hBridge1 : q11EdgeS004G004082F02LogP6 = N3.frac (1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761) (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641) := rfl
  have hBridge2 : q11EdgeS004G004082F02LogP5 = N3.frac (11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801) (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201) := rfl
  have hBridge3 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hInt4 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge8 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge10 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge9.trans hBridge8
  have hInt11 : (543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11880880631655084659358826742491649034771975582052793605260702501908016223123339493775954032142932415987446994015801 : Int) * (103507001222086032527961 : Int) * (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 : Int) = (1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761 : Int) * 543666626051992757164925690607136486348172417023685354043461228768073856217750267148621870329016407468545015735464409798201 * 3524248590936980073124441 := rfl
  have hBridge15 : (q11EdgeS004G004082F02LogP5 * (q11EdgeS004G004082F02LogY ^ 2)) = N3.frac (1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761) (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761 : Int) * 1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 = (1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761 : Int) * 1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 := rfl
  have hBridge19 : (q11EdgeS004G004082F02LogP5 * (q11EdgeS004G004082F02LogY ^ 2)) = q11EdgeS004G004082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02LogY ^ 2) 5 q11EdgeS004G004082F02LogP5 q11EdgeS004G004082F02LogP6 q11EdgeS004G004082F02LogP5_exact hBridge19
def q11EdgeS004G004082F02LogPositive : QI := ⟨((3429999854993 : Rat) / 1099511627776), ((1714999927747 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082F02LogPositive_exact : logPos q11EdgeS004G004082F02LogArgument q11EdgeS004G004082F02LogK = q11EdgeS004G004082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082F02LogArgument q11EdgeS004G004082F02LogK q11EdgeS004G004082F02LogDown q11EdgeS004G004082F02LogUp q11EdgeS004G004082F02LogY q11EdgeS004G004082F02LogH0 q11EdgeS004G004082F02LogP6 q11EdgeS004G004082F02LogPositive
    q11EdgeS004G004082F02LogDown_exact q11EdgeS004G004082F02LogUp_exact q11EdgeS004G004082F02LogY_exact q11EdgeS004G004082F02LogH0_exact q11EdgeS004G004082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F02LogDown = N3.frac (777786587995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082F02LogUp = N3.frac (194446646999) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082F02LogY = N3.frac (-321725039781) (1877298215771) := rfl
  have hBridge7 : q11EdgeS004G004082F02LogH0 = N3.frac (211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092) (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385) := rfl
  have hBridge8 : q11EdgeS004G004082F02LogP6 = N3.frac (1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761) (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (777786587995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 777786587994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1877298215771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1877298215770 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-321725039781 : Int) * 1 < (0 : Int) * 1877298215771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321725039780 rfl
  have hBridge16 : q11EdgeS004G004082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082F02LogY) = N3.frac (321725039781) (1877298215771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-321725039781) (1877298215771))
  have hInt18 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-321725039781 : Int) * (211397693982351667980923809338696941223385943655424053426230862049724621225571228380393990316469242294404097753603797211698092 : Int) * (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 : Int) = (-68011931506083754693094416508622332717796861530057528144978393441837576963892060425131292735019395756630086063467594394046225527261797852 : Int) * 1877298215771 * 209311651030017211508496390883747547244046380554118861306732573075708434643833852852219420076671316875389831058153797772307385 := rfl
  have hBridge22 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0) = N3.frac (-68011931506083754693094416508622332717796861530057528144978393441837576963892060425131292735019395756630086063467594394046225527261797852) (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-68011931506083754693094416508622332717796861530057528144978393441837576963892060425131292735019395756630086063467594394046225527261797852 : Int) * (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 : Int) = (-136023863012167509386188833017244665435593723060115056289956786883675153927784120850262585470038791513260172126935188788092451054523595704 : Int) * 1 * 392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) = N3.frac (-136023863012167509386188833017244665435593723060115056289956786883675153927784120850262585470038791513260172126935188788092451054523595704) (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3596934057977922999688991453868153044767752200747040238630913460151009832347365784159060159476956068738666713264464101094992087456482954541022910713752093339211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321725039781 : Int) * (1229754326060181121913911702784233506388993564405285687618755485709194245923113229700554435718984308211015875872080714111246491799208311761 : Int) * (3596934057977922999688991453868153044767752200747040238630913460151009832347365784159060159476956068738666713264464101094992087456482954541022910713752093339211 : Int) = (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341 : Int) * 1877298215771 * 1916016340803197536162216056593376383269111566936931871808411103713069301237571012608080974900477193012405222710926444035886860471347214868370930641 := rfl
  have hBridge32 : ((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) = N3.frac (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341) (3596934057977922999688991453868153044767752200747040238630913460151009832347365784159060159476956068738666713264464101094992087456482954541022910713752093339211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1877298215771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-321725039781 : Int) * (-321725039781 : Int) * (3524248590936980073124441 : Int) = (103507001222086032527961 : Int) * 1877298215771 * 1877298215771 := rfl
  have hBridge37 : (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) = N3.frac (103507001222086032527961) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082F02LogY ^ 2) = (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogY) := pow_two q11EdgeS004G004082F02LogY
  have hBridge39 : (q11EdgeS004G004082F02LogY ^ 2) = N3.frac (103507001222086032527961) (3524248590936980073124441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3524248590936980073124441 - (103507001222086032527961 : Int) * 1) * (3524248590936980073124441 : Int) = (3420741589714894040596480 : Int) * 1 * 3524248590936980073124441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2)) = N3.frac (3420741589714894040596480) (3524248590936980073124441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3596934057977922999688991453868153044767752200747040238630913460151009832347365784159060159476956068738666713264464101094992087456482954541022910713752093339211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3524248590936980073124441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3491292288299042454253621256157398661406944054154990526420856435480404700985513096231197912751407043630725865233893351146163447101316298352866780042290612142080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3420741589714894040596480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341 : Int) * 3524248590936980073124441 * (3491292288299042454253621256157398661406944054154990526420856435480404700985513096231197912751407043630725865233893351146163447101316298352866780042290612142080 : Int) = (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341 : Int) * 3596934057977922999688991453868153044767752200747040238630913460151009832347365784159060159476956068738666713264464101094992087456482954541022910713752093339211 * (3420741589714894040596480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))) = N3.frac (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341) (3491292288299042454253621256157398661406944054154990526420856435480404700985513096231197912751407043630725865233893351146163447101316298352866780042290612142080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3491292288299042454253621256157398661406944054154990526420856435480404700985513096231197912751407043630725865233893351146163447101316298352866780042290612142080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341 : Int) * (1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 : Int) = (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341 : Int) * 1 * 3491292288299042454253621256157398661406944054154990526420856435480404700985513096231197912751407043630725865233893351146163447101316298352866780042290612142080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2)))) = N3.frac (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341) (1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G004082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G004082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G004082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((194446646999 : Int) * 1099511627776 - (777786587995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G004082F02LogUp - q11EdgeS004G004082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (777786587995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (777786587995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (777786587995 : Int) = (1 : Int) * 1099511627776 * (777786587995 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082F02LogUp - q11EdgeS004G004082F02LogDown) / q11EdgeS004G004082F02LogDown) = N3.frac (1) (777786587995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-136023863012167509386188833017244665435593723060115056289956786883675153927784120850262585470038791513260172126935188788092451054523595704 : Int) * 1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 - (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341 : Int) * 392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835) * (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 : Int) = (-46530248570404778623207235172561352142657940248190587026225049635362616859042773162636910559280520000806887347470676643741702157761861058055623043068389140206449 : Int) * 392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 * 1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) = N3.frac (-46530248570404778623207235172561352142657940248190587026225049635362616859042773162636910559280520000806887347470676643741702157761861058055623043068389140206449) (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-46530248570404778623207235172561352142657940248190587026225049635362616859042773162636910559280520000806887347470676643741702157761861058055623043068389140206449 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080) * (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 : Int) = (7997813932657980283138551055989881408252427780054207767363540960575501922611508636931512758539999994094110977696248440182825147030437491704910755990654309759104769428792565011 : Int) * 134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) + ((q11EdgeS004G004082F02LogK : Rat) * L2.lo)) = N3.frac (7997813932657980283138551055989881408252427780054207767363540960575501922611508636931512758539999994094110977696248440182825147030437491704910755990654309759104769428792565011) (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26882950619902626897752883672411969692833469216993427053440594553199116197588450840980223928185834235956589162300978803825458542680135497317074206325637713494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-136023863012167509386188833017244665435593723060115056289956786883675153927784120850262585470038791513260172126935188788092451054523595704 : Int) * 1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 + (395642759472568616447818453435578973302592072168843523455814047801502495767069900892778266549446233896103847607367725814683665633596984365613575164341 : Int) * 392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835) * (26882950619902626897752883672411969692833469216993427053440594553199116197588450840980223928185834235956589162300978803825458542680135497317074206325637713494016 : Int) = (-9306049701895158732886333647919462062715755671918281582444629404633450699522277762901629164358533390438433465494136822441414476460115310096337490152779712979587 : Int) * 392940389018733505528321002013052260323245798516617808636187268984875318058684655826440076647331399190982292585549245499260208374266768835 * 1745646144149521227126810628078699330703472027077495263210428217740202350492756548115598956375703521815362932616946675573081723550658149176433390021145306071040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) = N3.frac (-9306049701895158732886333647919462062715755671918281582444629404633450699522277762901629164358533390438433465494136822441414476460115310096337490152779712979587) (26882950619902626897752883672411969692833469216993427053440594553199116197588450840980223928185834235956589162300978803825458542680135497317074206325637713494016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26882950619902626897752883672411969692833469216993427053440594553199116197588450840980223928185834235956589162300978803825458542680135497317074206325637713494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (777786587995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9306049701895158732886333647919462062715755671918281582444629404633450699522277762901629164358533390438433465494136822441414476460115310096337490152779712979587 : Int) * 777786587995 + (1 : Int) * 26882950619902626897752883672411969692833469216993427053440594553199116197588450840980223928185834235956589162300978803825458542680135497317074206325637713494016) * (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 : Int) = (-46530248509302976653732099298788752345662130974172940677079643273983395763731417526474901784104185571706635506906287076198620563639016457076337450111004662033551 : Int) * 26882950619902626897752883672411969692833469216993427053440594553199116197588450840980223928185834235956589162300978803825458542680135497317074206325637713494016 * 777786587995 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) + ((q11EdgeS004G004082F02LogUp - q11EdgeS004G004082F02LogDown) / q11EdgeS004G004082F02LogDown)) = N3.frac (-46530248509302976653732099298788752345662130974172940677079643273983395763731417526474901784104185571706635506906287076198620563639016457076337450111004662033551) (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-46530248509302976653732099298788752345662130974172940677079643273983395763731417526474901784104185571706635506906287076198620563639016457076337450111004662033551 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080) * (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 : Int) = (7997813933823404667639955048438119122436991061415367007923428714859484328686936083296716361905250499543878232311441529161439884029574780200449888233322230169372119724014674669 : Int) * 134414753099513134488764418362059848464167346084967135267202972765995580987942254204901119640929171179782945811504894019127292713400677486585371031628188567470080 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) + ((q11EdgeS004G004082F02LogUp - q11EdgeS004G004082F02LogDown) / q11EdgeS004G004082F02LogDown)) + ((q11EdgeS004G004082F02LogK : Rat) * L2.hi)) = N3.frac (7997813933823404667639955048438119122436991061415367007923428714859484328686936083296716361905250499543878232311441529161439884029574780200449888233322230169372119724014674669) (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3429999854993 : Int) * 2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 ≤ (7997813932657980283138551055989881408252427780054207767363540960575501922611508636931512758539999994094110977696248440182825147030437491704910755990654309759104769428792565011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613759398832185316877787814581156224848994434364891825982368994823755963975883603179975974661960669493722059516598172719639385866125065495072662428574242376874877490913345536 rfl
  have hInt115 : (7997813932657980283138551055989881408252427780054207767363540960575501922611508636931512758539999994094110977696248440182825147030437491704910755990654309759104769428792565011 : Int) * 1099511627776 < ((3429999854993 : Int)+1) * 2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949998556709675921387524730471560001045310720148794073126574424937817464901799162874198823176806786175355733824178156685712113946967690520425900033816439223125122509086654463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) + ((q11EdgeS004G004082F02LogK : Rat) * L2.lo))) = N3.frac (3429999854993) 1099511627776 := root129_rdn_cert (3429999854993 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3429999855494 : Int)-1) * 2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 < (7997813933823404667639955048438119122436991061415367007923428714859484328686936083296716361905250499543878232311441529161439884029574780200449888233322230169372119724014674669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132443680883176078368575833885661258784494707868088596141271781775304913126449077879831776358585957248427152550728201547463060748896464588122042543101508822930823023264006143 rfl
  have hInt119 : (7997813933823404667639955048438119122436991061415367007923428714859484328686936083296716361905250499543878232311441529161439884029574780200449888233322230169372119724014674669 : Int) * 1099511627776 ≤ (3429999855494 : Int) * 2563757955541861238265312545052716225894305154513685899108943419761573428877682766054174797838767455669077793340776329405351499813092756015498562462390681600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2431314274658685159896736711167054967109810446645597302967671637986268515751233688174343021480181498420650640790048127857888439064196291427376519919289172777069176976735993856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) + ((q11EdgeS004G004082F02LogUp - q11EdgeS004G004082F02LogDown) / q11EdgeS004G004082F02LogDown)) + ((q11EdgeS004G004082F02LogK : Rat) * L2.hi))) = N3.frac (3429999855494) 1099511627776 := root129_rup_cert (3429999855494 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082F02LogPositive.lo = N3.frac (3429999854993) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G004082F02LogPositive.hi = N3.frac (1714999927747) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3429999854993 : Int) * 1099511627776 = (3429999854993 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) + ((q11EdgeS004G004082F02LogK : Rat) * L2.lo))) = q11EdgeS004G004082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3429999855494 : Int) * 549755813888 = (1714999927747 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082F02LogY * q11EdgeS004G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F02LogY) * q11EdgeS004G004082F02LogP6) / ((1 : Rat) - (q11EdgeS004G004082F02LogY ^ 2))))) + ((q11EdgeS004G004082F02LogUp - q11EdgeS004G004082F02LogDown) / q11EdgeS004G004082F02LogDown)) + ((q11EdgeS004G004082F02LogK : Rat) * L2.hi))) = q11EdgeS004G004082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082F02LogValue : QI := ⟨((3429999854993 : Rat) / 1099511627776), ((1714999927747 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082F02LogValue_exact : logI q11EdgeS004G004082F02LogArgument = q11EdgeS004G004082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082F02LogArgument q11EdgeS004G004082F02LogK q11EdgeS004G004082F02LogPositive q11EdgeS004G004082F02LogValue q11EdgeS004G004082F02LogK_exact q11EdgeS004G004082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F02LogArgument = N3.frac (2570927333520442559291802450706495257207001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (2570927333520442559291802450706495257207001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2570927333520442559291802450706495257207000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F02LogPositive.lo = N3.frac (3429999854993) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G004082F02LogPositive.hi = N3.frac (1714999927747) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G004082F02LogValue.lo = N3.frac (3429999854993) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G004082F02LogValue.hi = N3.frac (1714999927747) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3429999854993 : Int) * 1099511627776 = (3429999854993 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G004082F02LogPositive.lo = q11EdgeS004G004082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1714999927747 : Int) * 549755813888 = (1714999927747 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G004082F02LogPositive.hi = q11EdgeS004G004082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082F02AtanMagnitude : Rat := ((1590837785247856427749 : Rat) / 200405774737500000000)
def q11EdgeS004G004082F02AtanReduced : Rat := ((200405774737500000000 : Rat) / 1590837785247856427749)
def q11EdgeS004G004082F02AtanRatio : Rat := ((-46424393311638613397 : Rat) / 386103347984054453588)
def q11EdgeS004G004082F02AtanDown : Rat := ((-132203360901 : Rat) / 1099511627776)
def q11EdgeS004G004082F02AtanUp : Rat := ((-33050840225 : Rat) / 274877906944)
def q11EdgeS004G004082F02AtanIndex : Nat := 1
theorem q11EdgeS004G004082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082F02AtanArgument = q11EdgeS004G004082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082F02AtanArgument = N3.frac (1590837785247856427749) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (1590837785247856427749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1590837785247856427749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082F02AtanMagnitude = N3.frac (1590837785247856427749) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1590837785247856427749 : Int) * 200405774737500000000 = (1590837785247856427749 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082F02AtanArgument = q11EdgeS004G004082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082F02AtanMagnitude = q11EdgeS004G004082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G004082F02AtanMagnitude = N3.frac (1590837785247856427749) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (1 : Int) * 200405774737500000000 < (1590837785247856427749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390432010510356427748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200405774737500000000 * (1590837785247856427749 : Int) = (200405774737500000000 : Int) * 1 * (1590837785247856427749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082F02AtanMagnitude) = N3.frac (200405774737500000000) (1590837785247856427749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082F02AtanReduced = N3.frac (200405774737500000000) (1590837785247856427749) := rfl
  have hInt14 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200405774737500000000 : Int) * 1590837785247856427749 = (200405774737500000000 : Int) * 1590837785247856427749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082F02AtanMagnitude) = q11EdgeS004G004082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082F02AtanIndex_exact : atIdx q11EdgeS004G004082F02AtanReduced = q11EdgeS004G004082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G004082F02AtanReduced = N3.frac (200405774737500000000) (1590837785247856427749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1590837785247856427749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590837785247856427748 rfl
  have hInt12 : (1 : Int) * 1590837785247856427749 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12408412652143572251 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1590837785247856427749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590837785247856427748 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (200405774737500000000 : Int) * 8 < (3 : Int) * 1590837785247856427749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3169267157843569283246 rfl
  have hBridge25 : q11EdgeS004G004082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082F02AtanIndex]
theorem q11EdgeS004G004082F02AtanRatio_exact : (q11EdgeS004G004082F02AtanReduced - (q11EdgeS004G004082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082F02AtanReduced * ((q11EdgeS004G004082F02AtanIndex : Rat) / 4)) = q11EdgeS004G004082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G004082F02AtanReduced = N3.frac (200405774737500000000) (1590837785247856427749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6363351140991425710996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200405774737500000000 : Int) * 4 - (1 : Int) * 1590837785247856427749) * (6363351140991425710996 : Int) = (-789214686297856427749 : Int) * 1590837785247856427749 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082F02AtanReduced - ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-789214686297856427749) (6363351140991425710996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200405774737500000000 : Int) * (1 : Int) * (1590837785247856427749 : Int) = (50101443684375000000 : Int) * 1590837785247856427749 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082F02AtanReduced * ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (50101443684375000000) (1590837785247856427749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1590837785247856427749 + (50101443684375000000 : Int) * 1) * (1590837785247856427749 : Int) = (1640939228932231427749 : Int) * 1 * 1590837785247856427749 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082F02AtanReduced * ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1640939228932231427749) (1590837785247856427749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6363351140991425710996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1590837785247856427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386103347984054453588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1640939228932231427749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-789214686297856427749 : Int) * 1590837785247856427749 * (386103347984054453588 : Int) = (-46424393311638613397 : Int) * 6363351140991425710996 * (1640939228932231427749 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082F02AtanReduced - ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F02AtanReduced * ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-46424393311638613397) (386103347984054453588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082F02AtanRatio = N3.frac (-46424393311638613397) (386103347984054453588) := rfl
  have hInt35 : (386103347984054453588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (386103347984054453588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-46424393311638613397 : Int) * 386103347984054453588 = (-46424393311638613397 : Int) * 386103347984054453588 := rfl
  have hBridge38 : ((q11EdgeS004G004082F02AtanReduced - ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F02AtanReduced * ((q11EdgeS004G004082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082F02AtanDown_exact : rdn q11EdgeS004G004082F02AtanRatio = q11EdgeS004G004082F02AtanDown := by
  have hBridge1 : q11EdgeS004G004082F02AtanRatio = N3.frac (-46424393311638613397) (386103347984054453588) := rfl
  have hInt2 : 0 < (386103347984054453588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-132203360901 : Int) * 386103347984054453588 ≤ (-46424393311638613397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27322658939687447716 rfl
  have hInt4 : (-46424393311638613397 : Int) * 1099511627776 < ((-132203360901 : Int)+1) * 386103347984054453588 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358780689044367005871 rfl
  have hBridge5 : (rdn q11EdgeS004G004082F02AtanRatio) = N3.frac (-132203360901) 1099511627776 := root129_rdn_cert (-132203360901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132203360901 : Int) * 1099511627776 = (-132203360901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082F02AtanRatio) = q11EdgeS004G004082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082F02AtanUp_exact : rup q11EdgeS004G004082F02AtanRatio = q11EdgeS004G004082F02AtanUp := by
  have hBridge1 : q11EdgeS004G004082F02AtanRatio = N3.frac (-46424393311638613397) (386103347984054453588) := rfl
  have hInt2 : 0 < (386103347984054453588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-132203360900 : Int)-1) * 386103347984054453588 < (-46424393311638613397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27322658939687447715 rfl
  have hInt4 : (-46424393311638613397 : Int) * 1099511627776 ≤ (-132203360900 : Int) * 386103347984054453588 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358780689044367005872 rfl
  have hBridge5 : (rup q11EdgeS004G004082F02AtanRatio) = N3.frac (-132203360900) 1099511627776 := root129_rup_cert (-132203360900 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F02AtanUp = N3.frac (-33050840225) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132203360900 : Int) * 274877906944 = (-33050840225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082F02AtanRatio) = q11EdgeS004G004082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082F02AtanH0 : Rat := ((989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G004082F02AtanH1 : Rat := ((815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G004082F02AtanH2 : Rat := ((134657929510819192758553664066989916713166907936801071104859229662769108677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G004082F02AtanH3 : Rat := ((15897883600869176028560454528119009316682255105815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G004082F02AtanH4 : Rat := ((13140884458059240421981727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F02AtanP1 : Rat := ((17477728633520055531801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082F02AtanP2 : Rat := ((305470998186966827607087217272222820922303601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082F02AtanP3 : Rat := ((5338939211722303092701468471405370583844872187236824421520032315401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082F02AtanP4 : Rat := ((93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082F02AtanP5 : Rat := ((1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082F02AtanP6 : Rat := ((28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082F02AtanH6_exact : hsum (-q11EdgeS004G004082F02AtanDown ^ 2) 6 0 = q11EdgeS004G004082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge8 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (-17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082F02AtanH5_exact : hsum (-q11EdgeS004G004082F02AtanDown ^ 2) 5 1 = q11EdgeS004G004082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge8 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (-17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17477728633520055531801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH6)) = q11EdgeS004G004082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F02AtanDown ^ 2) 5 0 q11EdgeS004G004082F02AtanH6 q11EdgeS004G004082F02AtanH5 q11EdgeS004G004082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_964a141eef723696 : q11EdgeS004G004082F02AtanH4 = N3.frac (13140884458059240421981727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanH4_exact : hsum (-q11EdgeS004G004082F02AtanDown ^ 2) 4 2 = q11EdgeS004G004082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge8 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (-17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F02AtanH4 = N3.frac (13140884458059240421981727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_964a141eef723696
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17477728633520055531801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17477728633520055531801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH5) = N3.frac (-17477728633520055531801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17477728633520055531801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13140884458059240421981727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH5)) = N3.frac (13140884458059240421981727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13140884458059240421981727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13140884458059240421981727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH5)) = q11EdgeS004G004082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F02AtanDown ^ 2) 4 1 q11EdgeS004G004082F02AtanH5 q11EdgeS004G004082F02AtanH4 q11EdgeS004G004082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cebb40df48ca6283 : q11EdgeS004G004082F02AtanH3 = N3.frac (15897883600869176028560454528119009316682255105815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanH3_exact : hsum (-q11EdgeS004G004082F02AtanDown ^ 2) 3 3 = q11EdgeS004G004082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge8 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (-17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F02AtanH3 = N3.frac (15897883600869176028560454528119009316682255105815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cebb40df48ca6283
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F02AtanH4 = N3.frac (13140884458059240421981727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_964a141eef723696
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17477728633520055531801 : Int) * (13140884458059240421981727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25519201395822295954296947394300557076143266703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH4) = N3.frac (-25519201395822295954296947394300557076143266703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25519201395822295954296947394300557076143266703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15897883600869176028560454528119009316682255105815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH4)) = N3.frac (15897883600869176028560454528119009316682255105815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15897883600869176028560454528119009316682255105815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15897883600869176028560454528119009316682255105815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH4)) = q11EdgeS004G004082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F02AtanDown ^ 2) 3 2 q11EdgeS004G004082F02AtanH4 q11EdgeS004G004082F02AtanH3 q11EdgeS004G004082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c381ab089ac5f2c : q11EdgeS004G004082F02AtanH2 = N3.frac (134657929510819192758553664066989916713166907936801071104859229662769108677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanH2_exact : hsum (-q11EdgeS004G004082F02AtanDown ^ 2) 2 4 = q11EdgeS004G004082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge8 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (-17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F02AtanH2 = N3.frac (134657929510819192758553664066989916713166907936801071104859229662769108677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c381ab089ac5f2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F02AtanH3 = N3.frac (15897883600869176028560454528119009316682255105815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cebb40df48ca6283
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17477728633520055531801 : Int) * (15897883600869176028560454528119009316682255105815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-277858895423280123872048698042961801109870424524317734100889567352522815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH3) = N3.frac (-277858895423280123872048698042961801109870424524317734100889567352522815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-277858895423280123872048698042961801109870424524317734100889567352522815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134657929510819192758553664066989916713166907936801071104859229662769108677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH3)) = N3.frac (134657929510819192758553664066989916713166907936801071104859229662769108677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134657929510819192758553664066989916713166907936801071104859229662769108677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134657929510819192758553664066989916713166907936801071104859229662769108677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH3)) = q11EdgeS004G004082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F02AtanDown ^ 2) 2 3 q11EdgeS004G004082F02AtanH3 q11EdgeS004G004082F02AtanH2 q11EdgeS004G004082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6cd79b9312cf5f07 : q11EdgeS004G004082F02AtanH1 = N3.frac (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanH1_exact : hsum (-q11EdgeS004G004082F02AtanDown ^ 2) 1 5 = q11EdgeS004G004082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge8 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (-17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F02AtanH1 = N3.frac (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd79b9312cf5f07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F02AtanH2 = N3.frac (134657929510819192758553664066989916713166907936801071104859229662769108677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c381ab089ac5f2c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17477728633520055531801 : Int) * (134657929510819192758553664066989916713166907936801071104859229662769108677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2353514750341769889705090277203900051417958060580673749160414992443486566109406231244291998537277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH2) = N3.frac (-2353514750341769889705090277203900051417958060580673749160414992443486566109406231244291998537277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2353514750341769889705090277203900051417958060580673749160414992443486566109406231244291998537277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH2)) = N3.frac (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH2)) = q11EdgeS004G004082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F02AtanDown ^ 2) 1 4 q11EdgeS004G004082F02AtanH2 q11EdgeS004G004082F02AtanH1 q11EdgeS004G004082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f699c762994368d3 : q11EdgeS004G004082F02AtanH0 = N3.frac (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanH0_exact : hsum (-q11EdgeS004G004082F02AtanDown ^ 2) 0 6 = q11EdgeS004G004082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge8 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (-17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F02AtanH0 = N3.frac (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f699c762994368d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F02AtanH1 = N3.frac (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd79b9312cf5f07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17477728633520055531801 : Int) * (815294464578525072052968086043665863967787366925569295182129774034224134727218393065107527474969929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4749831802771496775026448274583768239927466676521339144423368319916799442749572982159423699882686421505173587380859404043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH1) = N3.frac (-4749831802771496775026448274583768239927466676521339144423368319916799442749572982159423699882686421505173587380859404043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4749831802771496775026448274583768239927466676521339144423368319916799442749572982159423699882686421505173587380859404043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH1)) = N3.frac (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F02AtanDown ^ 2)) * q11EdgeS004G004082F02AtanH1)) = q11EdgeS004G004082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F02AtanDown ^ 2) 0 5 q11EdgeS004G004082F02AtanH1 q11EdgeS004G004082F02AtanH0 q11EdgeS004G004082F02AtanH1_exact hBridge33
theorem q11EdgeS004G004082F02AtanP0_exact : (q11EdgeS004G004082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b72bddec482356fc : q11EdgeS004G004082F02AtanP1 = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanP1_exact : (q11EdgeS004G004082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G004082F02AtanP1 = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b72bddec482356fc
  have hBridge2 : q11EdgeS004G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge10 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17477728633520055531801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02AtanP0 * (q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17477728633520055531801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17477728633520055531801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F02AtanP0 * (q11EdgeS004G004082F02AtanDown ^ 2)) = q11EdgeS004G004082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02AtanDown ^ 2) 0 q11EdgeS004G004082F02AtanP0 q11EdgeS004G004082F02AtanP1 q11EdgeS004G004082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aa23f8b3eece407a : q11EdgeS004G004082F02AtanP2 = N3.frac (305470998186966827607087217272222820922303601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanP2_exact : (q11EdgeS004G004082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G004082F02AtanP2 = N3.frac (305470998186966827607087217272222820922303601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa23f8b3eece407a
  have hBridge2 : q11EdgeS004G004082F02AtanP1 = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b72bddec482356fc
  have hBridge3 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge10 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17477728633520055531801 : Int) * (17477728633520055531801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (305470998186966827607087217272222820922303601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02AtanP1 * (q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (305470998186966827607087217272222820922303601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305470998186966827607087217272222820922303601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (305470998186966827607087217272222820922303601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F02AtanP1 * (q11EdgeS004G004082F02AtanDown ^ 2)) = q11EdgeS004G004082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02AtanDown ^ 2) 1 q11EdgeS004G004082F02AtanP1 q11EdgeS004G004082F02AtanP2 q11EdgeS004G004082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6466fc3f362a168 : q11EdgeS004G004082F02AtanP3 = N3.frac (5338939211722303092701468471405370583844872187236824421520032315401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanP3_exact : (q11EdgeS004G004082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G004082F02AtanP3 = N3.frac (5338939211722303092701468471405370583844872187236824421520032315401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6466fc3f362a168
  have hBridge2 : q11EdgeS004G004082F02AtanP2 = N3.frac (305470998186966827607087217272222820922303601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa23f8b3eece407a
  have hBridge3 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge10 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305470998186966827607087217272222820922303601 : Int) * (17477728633520055531801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5338939211722303092701468471405370583844872187236824421520032315401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02AtanP2 * (q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (5338939211722303092701468471405370583844872187236824421520032315401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5338939211722303092701468471405370583844872187236824421520032315401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5338939211722303092701468471405370583844872187236824421520032315401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F02AtanP2 * (q11EdgeS004G004082F02AtanDown ^ 2)) = q11EdgeS004G004082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02AtanDown ^ 2) 2 q11EdgeS004G004082F02AtanP2 q11EdgeS004G004082F02AtanP3 q11EdgeS004G004082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a5b81a3afbef028 : q11EdgeS004G004082F02AtanP4 = N3.frac (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanP4_exact : (q11EdgeS004G004082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G004082F02AtanP4 = N3.frac (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a5b81a3afbef028
  have hBridge2 : q11EdgeS004G004082F02AtanP3 = N3.frac (5338939211722303092701468471405370583844872187236824421520032315401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6466fc3f362a168
  have hBridge3 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge10 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5338939211722303092701468471405370583844872187236824421520032315401 : Int) * (17477728633520055531801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02AtanP3 * (q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F02AtanP3 * (q11EdgeS004G004082F02AtanDown ^ 2)) = q11EdgeS004G004082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02AtanDown ^ 2) 3 q11EdgeS004G004082F02AtanP3 q11EdgeS004G004082F02AtanP4 q11EdgeS004G004082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8fbadec06f58f6df : q11EdgeS004G004082F02AtanP5 = N3.frac (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanP5_exact : (q11EdgeS004G004082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G004082F02AtanP5 = N3.frac (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fbadec06f58f6df
  have hBridge2 : q11EdgeS004G004082F02AtanP4 = N3.frac (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a5b81a3afbef028
  have hBridge3 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge10 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93312530733341890879018362891835756390871804417923310208614650951233409171393572417567201 : Int) * (17477728633520055531801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02AtanP4 * (q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F02AtanP4 * (q11EdgeS004G004082F02AtanDown ^ 2)) = q11EdgeS004G004082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02AtanDown ^ 2) 4 q11EdgeS004G004082F02AtanP4 q11EdgeS004G004082F02AtanP5 q11EdgeS004G004082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3596a4c3608e159 : q11EdgeS004G004082F02AtanP6 = N3.frac (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanP6_exact : (q11EdgeS004G004082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G004082F02AtanP6 = N3.frac (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3596a4c3608e159
  have hBridge2 : q11EdgeS004G004082F02AtanP5 = N3.frac (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fbadec06f58f6df
  have hBridge3 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132203360901 : Int) * (-132203360901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17477728633520055531801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F02AtanDown ^ 2) = (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanDown) := pow_two q11EdgeS004G004082F02AtanDown
  have hBridge10 : (q11EdgeS004G004082F02AtanDown ^ 2) = N3.frac (17477728633520055531801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1630891090264349751788806053630461287472510924438516057899825056540248226692993926278180616179257348950710059001 : Int) * (17477728633520055531801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F02AtanP5 * (q11EdgeS004G004082F02AtanDown ^ 2)) = N3.frac (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F02AtanP5 * (q11EdgeS004G004082F02AtanDown ^ 2)) = q11EdgeS004G004082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F02AtanDown ^ 2) 5 q11EdgeS004G004082F02AtanP5 q11EdgeS004G004082F02AtanP6 q11EdgeS004G004082F02AtanP5_exact hBridge19
def q11EdgeS004G004082F02AtanSeries : QI := ⟨((-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781 : Rat) / (5005 * 2 ^ 520)), ((-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G004082F02AtanShifted : QI := ⟨((205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211 : Rat) / (477313995361328125 * 2 ^ 520)), ((205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G004082F02AtanPositive : QI := ⟨((2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G004082F02AtanValue : QI := ⟨((1589323669893 : Rat) / 1099511627776), ((1589323669895 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4a9108577673d1b2 : q11EdgeS004G004082F02AtanSeries.lo = N3.frac (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ef6f3601a0d3849 : q11EdgeS004G004082F02AtanSeries.hi = N3.frac (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanSeries_exact : atser q11EdgeS004G004082F02AtanRatio = q11EdgeS004G004082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082F02AtanRatio q11EdgeS004G004082F02AtanDown q11EdgeS004G004082F02AtanUp q11EdgeS004G004082F02AtanH0 q11EdgeS004G004082F02AtanP6 q11EdgeS004G004082F02AtanSeries
    q11EdgeS004G004082F02AtanDown_exact q11EdgeS004G004082F02AtanUp_exact q11EdgeS004G004082F02AtanH0_exact q11EdgeS004G004082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F02AtanDown = N3.frac (-132203360901) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082F02AtanUp = N3.frac (-33050840225) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082F02AtanH0 = N3.frac (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f699c762994368d3
  have hBridge7 : q11EdgeS004G004082F02AtanP6 = N3.frac (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3596a4c3608e159
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-132203360901 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132203360900 rfl
  have hBridge11 : q11EdgeS004G004082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-132203360901 : Int) * (989416371260688310242502432946575803377009263562729713295380483948232535033734286950254037312970378681317547622126925545717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-130804169611134581032661403972206713786004770236803785339505444135520223230134900147422329128518943261128860214472300311149980925811017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanH0) = N3.frac (-130804169611134581032661403972206713786004770236803785339505444135520223230134900147422329128518943261128860214472300311149980925811017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G004082F02AtanDown) = N3.frac (132203360901) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-132203360901) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (132203360901 : Int) * (28504271906465967129222597636258836728315986056053811361163712832202711975563518530500620638433251437441331249236696024703325141790801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3768360546070755567858617978871036515443992390536165639256500382900819986096378533137174726467280170982933339156728105326685705174916262044871701 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G004082F02AtanDown) * q11EdgeS004G004082F02AtanP6) = N3.frac (3768360546070755567858617978871036515443992390536165639256500382900819986096378533137174726467280170982933339156728105326685705174916262044871701) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3768360546070755567858617978871036515443992390536165639256500382900819986096378533137174726467280170982933339156728105326685705174916262044871701 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3768360546070755567858617978871036515443992390536165639256500382900819986096378533137174726467280170982933339156728105326685705174916262044871701 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G004082F02AtanDown) * q11EdgeS004G004082F02AtanP6) / (13 : Rat)) = N3.frac (3768360546070755567858617978871036515443992390536165639256500382900819986096378533137174726467280170982933339156728105326685705174916262044871701) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-130804169611134581032661403972206713786004770236803785339505444135520223230134900147422329128518943261128860214472300311149980925811017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3768360546070755567858617978871036515443992390536165639256500382900819986096378533137174726467280170982933339156728105326685705174916262044871701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanH0) - (((-q11EdgeS004G004082F02AtanDown) * q11EdgeS004G004082F02AtanP6) / (13 : Rat))) = N3.frac (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-130804169611134581032661403972206713786004770236803785339505444135520223230134900147422329128518943261128860214472300311149980925811017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3768360546070755567858617978871036515443992390536165639256500382900819986096378533137174726467280170982933339156728105326685705174916262044871701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2055722993428523149424317537503935698517411553514513433738125728543792152501351719608048985709615643499991725975117689836742539573049441404787840897093948028011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanH0) + (((-q11EdgeS004G004082F02AtanDown) * q11EdgeS004G004082F02AtanP6) / (13 : Rat))) = N3.frac (-2055722993428523149424317537503935698517411553514513433738125728543792152501351719608048985709615643499991725975117689836742539573049441404787840897093948028011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33050840225 : Int) * 1099511627776 - (-132203360901 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G004082F02AtanUp - q11EdgeS004G004082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2055722993428523149424317537503935698517411553514513433738125728543792152501351719608048985709615643499991725975117689836742539573049441404787840897093948028011 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanH0) + (((-q11EdgeS004G004082F02AtanDown) * q11EdgeS004G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F02AtanUp - q11EdgeS004G004082F02AtanDown)) = N3.frac (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G004082F02AtanSeries.lo = N3.frac (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a9108577673d1b2
  have hBridge53 : q11EdgeS004G004082F02AtanSeries.hi = N3.frac (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ef6f3601a0d3849
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanH0) - (((-q11EdgeS004G004082F02AtanDown) * q11EdgeS004G004082F02AtanP6) / (13 : Rat))) = q11EdgeS004G004082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G004082F02AtanDown * q11EdgeS004G004082F02AtanH0) + (((-q11EdgeS004G004082F02AtanDown) * q11EdgeS004G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F02AtanUp - q11EdgeS004G004082F02AtanDown)) = q11EdgeS004G004082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d399254a7c754f00 : q11EdgeS004G004082F02AtanShifted.lo = N3.frac (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_443719f365fe6c8d : q11EdgeS004G004082F02AtanShifted.hi = N3.frac (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanShifted_exact : atanS q11EdgeS004G004082F02AtanReduced = q11EdgeS004G004082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082F02AtanReduced q11EdgeS004G004082F02AtanRatio q11EdgeS004G004082F02AtanIndex q11EdgeS004G004082F02AtanSeries q11EdgeS004G004082F02AtanShifted
    q11EdgeS004G004082F02AtanIndex_exact q11EdgeS004G004082F02AtanRatio_exact q11EdgeS004G004082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082F02AtanSeries.lo = N3.frac (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a9108577673d1b2
  have hBridge9 : q11EdgeS004G004082F02AtanSeries.hi = N3.frac (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ef6f3601a0d3849
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2055722993431424787044792019291186834361142251631405307878838576086019657796185350997343197180131268039371531706774548507893220214150989397772526418868499237781 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082F02AtanSeries.lo) = N3.frac (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2055722993412898797929985996385870804382296756154241700034087547933742071918426734055256058780913511454158948659462756046479899425457724286513003029135965697131 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082F02AtanSeries.hi) = N3.frac (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082F02AtanShifted.lo = N3.frac (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d399254a7c754f00
  have hBridge21 : q11EdgeS004G004082F02AtanShifted.hi = N3.frac (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_443719f365fe6c8d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082F02AtanSeries.lo) = q11EdgeS004G004082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082F02AtanSeries.hi) = q11EdgeS004G004082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85c826a25ac6d482 : q11EdgeS004G004082F02AtanPositive.lo = N3.frac (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14f6f33c5f6ffec9 : q11EdgeS004G004082F02AtanPositive.hi = N3.frac (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F02AtanPositive_exact : atanP q11EdgeS004G004082F02AtanMagnitude = q11EdgeS004G004082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082F02AtanMagnitude q11EdgeS004G004082F02AtanReduced q11EdgeS004G004082F02AtanShifted q11EdgeS004G004082F02AtanPositive
    q11EdgeS004G004082F02AtanReduced_exact q11EdgeS004G004082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F02AtanMagnitude = N3.frac (1590837785247856427749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (1 : Int) * 200405774737500000000 < (1590837785247856427749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390432010510356427748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082F02AtanShifted.lo = N3.frac (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d399254a7c754f00
  have hBridge24 : q11EdgeS004G004082F02AtanShifted.hi = N3.frac (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_443719f365fe6c8d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (205307360888356596190759194734607876487824894251843930478714933865333801826605948432709904172132601329572024133965272192953921926286948405496771343895822444555898653756392837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F02AtanShifted.hi) = N3.frac (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (205307360886589820187001304491624084030022130410542395740442786512209676398236625984426634096132099208019938825048954013911612277085781603497171988229555493668987928010521211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F02AtanShifted.lo) = N3.frac (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082F02AtanPositive.lo = N3.frac (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85c826a25ac6d482
  have hBridge46 : q11EdgeS004G004082F02AtanPositive.hi = N3.frac (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14f6f33c5f6ffec9
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F02AtanShifted.hi) = q11EdgeS004G004082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F02AtanShifted.lo) = q11EdgeS004G004082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082F02AtanValue_exact : atanI q11EdgeS004G004082F02AtanArgument = q11EdgeS004G004082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082F02AtanArgument q11EdgeS004G004082F02AtanMagnitude q11EdgeS004G004082F02AtanPositive q11EdgeS004G004082F02AtanValue
    q11EdgeS004G004082F02AtanMagnitude_exact q11EdgeS004G004082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F02AtanArgument = N3.frac (1590837785247856427749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (1590837785247856427749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1590837785247856427749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F02AtanPositive.lo = N3.frac (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85c826a25ac6d482
  have hBridge10 : q11EdgeS004G004082F02AtanPositive.hi = N3.frac (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14f6f33c5f6ffec9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1589323669893 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 245158002574238908095439665582750275675385413169514955358778288934440488653986287558450617967061745494183594225336231037831298722613707134654772044136222230328577462766665728 rfl
  have hInt13 : (2368178525607254173806237319472658618726556529518370131508816435764956993082805346301579645572299326613392067643573960519293768680349951084181425542616949126942425760926497403 : Int) * 1099511627776 < ((1589323669893 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1393173996677780097846161777679463100009043930875038971777609040797674476446553327160626063242053285159835191180507584502281938178601932088536156014346465769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G004082F02AtanPositive.lo) = N3.frac (1589323669893) 1099511627776 := root129_rdn_cert (1589323669893 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1589323669895 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 549416772136459512895975189171703655879456749106713520979265087392785194336501367355235972597740897993951112441184169753833342403132795803021376146068040579257458715938258943 rfl
  have hInt17 : (2368178525609020949818186869711902506214067300575982733125510729838303888146856605398523490473802526808539536358535853851606172256580336963881591082789294273945291126964782469 : Int) * 1099511627776 ≤ (1589323669895 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1088915227115559493045626254090509719804972594937840406157122242339329770764038247363840708611374132660067672964659645786279894498082843420169551912414647420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G004082F02AtanPositive.hi) = N3.frac (1589323669895) 1099511627776 := root129_rup_cert (1589323669895 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082F02AtanValue.lo = N3.frac (1589323669893) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G004082F02AtanValue.hi = N3.frac (1589323669895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1589323669893 : Int) * 1099511627776 = (1589323669893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082F02AtanPositive.lo) = q11EdgeS004G004082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1589323669895 : Int) * 1099511627776 = (1589323669895 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082F02AtanPositive.hi) = q11EdgeS004G004082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082F02 : EV := ⟨⟨((1925256238753 : Rat) / 549755813888), ((3850512478691 : Rat) / 1099511627776)⟩, ⟨((3429999854993 : Rat) / 2199023255552), ((1714999927747 : Rat) / 1099511627776)⟩, ⟨((1589323669893 : Rat) / 1099511627776), ((1589323669895 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G004082F02AtU_exact : edge q11EdgeS004G004082F02U q11EdgeS004G004082Y = q11EdgeS004G004082F02 := by
  refine q11Edge082_exact q11EdgeS004G004082F02U q11EdgeS004G004082Y q11EdgeS004G004082F02LogArgument q11EdgeS004G004082F02AtanArgument q11EdgeS004G004082F02LogValue q11EdgeS004G004082F02AtanValue q11EdgeS004G004082F02
    q11EdgeS004G004082F02LogArgument_exact q11EdgeS004G004082F02AtanArgument_exact q11EdgeS004G004082F02LogValue_exact q11EdgeS004G004082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F02U = N3.frac (1590837785247856427749) (337007526277920005000) := rfl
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
  have hInt17 : 0 < (337007526277920005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337007526277920004999 rfl
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (1590837785247856427749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1590837785247856427749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082F02LogValue.lo = N3.frac (3429999854993) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G004082F02LogValue.hi = N3.frac (1714999927747) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3429999854993 : Int) * (2199023255552 : Int) = (3429999854993 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.lo) = N3.frac (3429999854993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1714999927747 : Int) * (1099511627776 : Int) = (1714999927747 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.hi) = N3.frac (1714999927747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082F02AtanValue.lo = N3.frac (1589323669893) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G004082F02AtanValue.hi = N3.frac (1589323669895) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3429999854993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1230976599441 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.lo) - (1 : Rat)) = N3.frac (1230976599441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1590837785247856427749 : Int) * (1230976599441 : Int) * (741087387581197838530128117760000 : Int) = (1958284087146658140765057930288309 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.lo) - (1 : Rat))) = N3.frac (1958284087146658140765057930288309) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (1589323669893 : Int) * (2315898086191243245406650368 : Int) = (1990685258584708554550546875 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.lo) = N3.frac (1990685258584708554550546875) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1958284087146658140765057930288309 : Int) * 2315898086191243245406650368 + (1990685258584708554550546875 : Int) * 741087387581197838530128117760000) * (741087387581197838530128117760000 : Int) = (2595303369893764878221232930288309 : Int) * 741087387581197838530128117760000 * 2315898086191243245406650368 := rfl
  have hBridge57 : ((q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.lo)) = N3.frac (2595303369893764878221232930288309) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1714999927747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (615488299971 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.hi) - (1 : Rat)) = N3.frac (615488299971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1590837785247856427749 : Int) * (615488299971 : Int) * (370543693790598919265064058880000 : Int) = (979142043971833935587117000295279 : Int) * 337007526277920005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.hi) - (1 : Rat))) = N3.frac (979142043971833935587117000295279) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (1589323669895 : Int) * (2315898086191243245406650368 : Int) = (1990685258587213626734765625 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.hi) = N3.frac (1990685258587213626734765625) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((979142043971833935587117000295279 : Int) * 2315898086191243245406650368 + (1990685258587213626734765625 : Int) * 370543693790598919265064058880000) * (370543693790598919265064058880000 : Int) = (1297651685345788115864679500295279 : Int) * 370543693790598919265064058880000 * 2315898086191243245406650368 := rfl
  have hBridge77 : ((q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.hi)) = N3.frac (1297651685345788115864679500295279) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (741087387581197838530128117760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3850512477506 : Int) * 741087387581197838530128117760000 ≤ (2595303369893764878221232930288309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704307464270466487302842465910784 rfl
  have hInt80 : (2595303369893764878221232930288309 : Int) * 1099511627776 < ((3850512477506 : Int)+1) * 741087387581197838530128117760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36779923310731351227285651849215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.lo))) = N3.frac (3850512477506) 1099511627776 := root129_rdn_cert (3850512477506 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (370543693790598919265064058880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3850512478691 : Int)-1) * 370543693790598919265064058880000 < (1297651685345788115864679500295279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229850261012844634539580670869503 rfl
  have hInt84 : (1297651685345788115864679500295279 : Int) * 1099511627776 ≤ (3850512478691 : Int) * 370543693790598919265064058880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140693432777754284725483388010496 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.hi))) = N3.frac (3850512478691) 1099511627776 := root129_rup_cert (3850512478691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082F02.g.lo = N3.frac (1925256238753) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3850512477506 : Int) * 549755813888 = (1925256238753 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.lo))) = q11EdgeS004G004082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082F02.g.hi = N3.frac (3850512478691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3850512478691 : Int) * 1099511627776 = (3850512478691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F02AtanValue.hi))) = q11EdgeS004G004082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082F02.l.lo = N3.frac (3429999854993) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3429999854993 : Int) * 2199023255552 = (3429999854993 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.lo) = q11EdgeS004G004082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082F02.l.hi = N3.frac (1714999927747) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1714999927747 : Int) * 1099511627776 = (1714999927747 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F02LogValue.hi) = q11EdgeS004G004082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082F02.a.lo = N3.frac (1589323669893) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1589323669893 : Int) * 1099511627776 = (1589323669893 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G004082F02AtanValue.lo = q11EdgeS004G004082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082F02.a.hi = N3.frac (1589323669895) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1589323669895 : Int) * 1099511627776 = (1589323669895 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G004082F02AtanValue.hi = q11EdgeS004G004082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082F02_exact : edge (q11EdgeS004G004082X + frequencyEdge 2) q11EdgeS004G004082Y = q11EdgeS004G004082F02 := by
  rw [q11EdgeS004G004082F02U_exact]
  exact q11EdgeS004G004082F02AtU_exact

end Li2Lean.P0.Q11Data
end
