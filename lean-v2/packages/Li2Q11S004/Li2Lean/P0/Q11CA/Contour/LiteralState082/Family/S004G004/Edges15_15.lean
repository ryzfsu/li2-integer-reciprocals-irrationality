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
def q11EdgeS004G004082E2U : Rat := ((74303916997216405249 : Rat) / 337007526277920005000)
def q11EdgeS004G004082E2LogArgument : Rat := ((45683546629266818207234119065737794752001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082E2AtanArgument : Rat := ((74303916997216405249 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082E2U_exact : q11EdgeS004G004082X - 2 = q11EdgeS004G004082E2U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 1 - (2 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (74303916997216405249 : Int) * 337007526277920005000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082X - (2 : Rat)) = N3.frac (74303916997216405249) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082E2U = N3.frac (74303916997216405249) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74303916997216405249 : Int) * 337007526277920005000 = (74303916997216405249 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X - (2 : Rat)) = q11EdgeS004G004082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082E2LogArgument_exact : q11EdgeS004G004082E2U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082E2LogArgument := by
  have hBridge1 : q11EdgeS004G004082E2U = N3.frac (74303916997216405249) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74303916997216405249 : Int) * (74303916997216405249 : Int) * (113574072767962942699154789179200025000000 : Int) = (5521072081129225013327869065737794752001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082E2U * q11EdgeS004G004082E2U) = N3.frac (5521072081129225013327869065737794752001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2U ^ 2) = (q11EdgeS004G004082E2U * q11EdgeS004G004082E2U) := pow_two q11EdgeS004G004082E2U
  have hBridge8 : (q11EdgeS004G004082E2U ^ 2) = N3.frac (5521072081129225013327869065737794752001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5521072081129225013327869065737794752001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (45683546629266818207234119065737794752001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082E2U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (45683546629266818207234119065737794752001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082E2LogArgument = N3.frac (45683546629266818207234119065737794752001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45683546629266818207234119065737794752001 : Int) * 113574072767962942699154789179200025000000 = (45683546629266818207234119065737794752001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082E2U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082E2AtanArgument_exact : q11EdgeS004G004082E2U / q11EdgeS004G004082Y = q11EdgeS004G004082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G004082E2U = N3.frac (74303916997216405249) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74303916997216405249 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (74303916997216405249 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082E2U / q11EdgeS004G004082Y) = N3.frac (74303916997216405249) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082E2AtanArgument = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74303916997216405249 : Int) * 200405774737500000000 = (74303916997216405249 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082E2U / q11EdgeS004G004082Y) = q11EdgeS004G004082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082E2LogK : Int := -1
def q11EdgeS004G004082E2LogDown : Rat := ((884525657885 : Rat) / 1099511627776)
def q11EdgeS004G004082E2LogUp : Rat := ((442262828943 : Rat) / 549755813888)
def q11EdgeS004G004082E2LogY : Rat := ((-214985969891 : Rat) / 1984037285661)
theorem q11EdgeS004G004082E2LogK_exact : logRed q11EdgeS004G004082E2LogArgument = q11EdgeS004G004082E2LogK := by
  have hBridge1 : q11EdgeS004G004082E2LogArgument = N3.frac (45683546629266818207234119065737794752001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18217663699771956549166428537863934248001 : Int) * 45683546629266818207234119065737794752001 + (-7327794705444380408940705698223608570729 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082E2LogArgument.num = (45683546629266818207234119065737794752001 : Int) ∧ q11EdgeS004G004082E2LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (18217663699771956549166428537863934248001) (-7327794705444380408940705698223608570729) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 45683546629266818207234119065737794752001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (45683546629266818207234119065737794752001 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 45683546629266818207234119065737794752001 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56787036383981471349577394589600012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45683546629266818207234119065737794752001 : Int) * 2 * (56787036383981471349577394589600012500000 : Int) = (45683546629266818207234119065737794752001 : Int) * 113574072767962942699154789179200025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G004082E2LogArgument / pow2z (-1 : Int)) = N3.frac (45683546629266818207234119065737794752001) (56787036383981471349577394589600012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (56787036383981471349577394589600012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56787036383981471349577394589600012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (45683546629266818207234119065737794752001 : Int) * 3 ≤ (4 : Int) * 56787036383981471349577394589600012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90097505648125430776607221161186665743997 rfl
  have hBridge43 : (q11EdgeS004G004082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (56787036383981471349577394589600012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56787036383981471349577394589600012499999 rfl
  have hInt46 : (2 : Int) * 56787036383981471349577394589600012500000 ≤ (45683546629266818207234119065737794752001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23476567119837511922547568018013359256003 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (135 : Int) - 136 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G004082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 45683546629266818207234119065737794752001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G004082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G004082E2LogDown_exact : rdn (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK) = q11EdgeS004G004082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G004082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G004082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G004082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G004082E2LogArgument = N3.frac (45683546629266818207234119065737794752001) (113574072767962942699154789179200025000000) := rfl
  have hInt11 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56787036383981471349577394589600012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45683546629266818207234119065737794752001 : Int) * 2 * (56787036383981471349577394589600012500000 : Int) = (45683546629266818207234119065737794752001 : Int) * 113574072767962942699154789179200025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK) = N3.frac (45683546629266818207234119065737794752001) (56787036383981471349577394589600012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (56787036383981471349577394589600012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (884525657885 : Int) * 56787036383981471349577394589600012500000 ≤ (45683546629266818207234119065737794752001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45314867325036586604568422610486180679776 rfl
  have hInt19 : (45683546629266818207234119065737794752001 : Int) * 1099511627776 < ((884525657885 : Int)+1) * 56787036383981471349577394589600012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11472169058944884745008971979113831820223 rfl
  have hBridge20 : (rdn (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK)) = N3.frac (884525657885) 1099511627776 := root129_rdn_cert (884525657885 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G004082E2LogDown = N3.frac (884525657885) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (884525657885 : Int) * 1099511627776 = (884525657885 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK)) = q11EdgeS004G004082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G004082E2LogUp_exact : rup (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK) = q11EdgeS004G004082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G004082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G004082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G004082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G004082E2LogArgument = N3.frac (45683546629266818207234119065737794752001) (113574072767962942699154789179200025000000) := rfl
  have hInt18 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56787036383981471349577394589600012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45683546629266818207234119065737794752001 : Int) * 2 * (56787036383981471349577394589600012500000 : Int) = (45683546629266818207234119065737794752001 : Int) * 113574072767962942699154789179200025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK) = N3.frac (45683546629266818207234119065737794752001) (56787036383981471349577394589600012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (56787036383981471349577394589600012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((884525657886 : Int)-1) * 56787036383981471349577394589600012500000 < (45683546629266818207234119065737794752001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45314867325036586604568422610486180679775 rfl
  have hInt26 : (45683546629266818207234119065737794752001 : Int) * 1099511627776 ≤ (884525657886 : Int) * 56787036383981471349577394589600012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11472169058944884745008971979113831820224 rfl
  have hBridge27 : (rup (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK)) = N3.frac (884525657886) 1099511627776 := root129_rup_cert (884525657886 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G004082E2LogUp = N3.frac (442262828943) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (884525657886 : Int) * 549755813888 = (442262828943 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G004082E2LogArgument / pow2z q11EdgeS004G004082E2LogK)) = q11EdgeS004G004082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G004082E2LogY_exact : logCoordinate q11EdgeS004G004082E2LogDown = q11EdgeS004G004082E2LogY := by
  have hBridge1 : q11EdgeS004G004082E2LogDown = N3.frac (884525657885) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((884525657885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-214985969891 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082E2LogDown - (1 : Rat)) = N3.frac (-214985969891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((884525657885 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1984037285661 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082E2LogDown + (1 : Rat)) = N3.frac (1984037285661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-214985969891 : Int) * 1099511627776 * (1984037285661 : Int) = (-214985969891 : Int) * 1099511627776 * (1984037285661 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082E2LogDown - (1 : Rat)) / (q11EdgeS004G004082E2LogDown + (1 : Rat))) = N3.frac (-214985969891) (1984037285661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082E2LogDown = ((q11EdgeS004G004082E2LogDown - (1 : Rat)) / (q11EdgeS004G004082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082E2LogDown = N3.frac (-214985969891) (1984037285661) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt23 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-214985969891 : Int) * 1984037285661 = (-214985969891 : Int) * 1984037285661 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082E2LogDown = q11EdgeS004G004082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082E2LogH0 : Rat := ((1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092 : Rat) / 1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335)
def q11EdgeS004G004082E2LogH1 : Rat := ((134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397 : Rat) / 400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135)
def q11EdgeS004G004082E2LogH2 : Rat := ((20503978820443335440518477257549108027268534412645770776993911268203711392 : Rat) / 101659443201493431174859300046839348819803339353038238945284514214550279935)
def q11EdgeS004G004082E2LogH3 : Rat := ((5212713882148559569629615863993946321692881542407 : Rat) / 36155644150748638531009626468937173539296339367229)
def q11EdgeS004G004082E2LogH4 : Rat := ((147193313687116226616980 : Rat) / 1312134650297689505402307)
def q11EdgeS004G004082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082E2LogP1 : Rat := ((46218967249973958551881 : Rat) / 3936403950893068516206921)
def q11EdgeS004G004082E2LogP2 : Rat := ((2136192933654165344824491407951520134568638161 : Rat) / 15495276064606559370432697058115931516841288300241)
def q11EdgeS004G004082E2LogP3 : Rat := ((98732631240187661341074196026102203949182749264707674160885834930841 : Rat) / 60995665920896058704915580028103609291882003611822943367170708528730167961)
def q11EdgeS004G004082E2LogP4 : Rat := ((4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921 : Rat) / 240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081)
def q11EdgeS004G004082E2LogP5 : Rat := ((210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401 : Rat) / 945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601)
def q11EdgeS004G004082E2LogP6 : Rat := ((9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281 : Rat) / 3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521)
theorem q11EdgeS004G004082E2LogH6_exact : hsum (q11EdgeS004G004082E2LogY ^ 2) 6 0 = q11EdgeS004G004082E2LogH6 := by
  have hBridge1 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt2 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge6 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge8 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082E2LogH5_exact : hsum (q11EdgeS004G004082E2LogY ^ 2) 5 1 = q11EdgeS004G004082E2LogH5 := by
  have hBridge1 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt2 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge6 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge8 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46218967249973958551881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3936403950893068516206921 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH6)) = q11EdgeS004G004082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 5 0 q11EdgeS004G004082E2LogH6 q11EdgeS004G004082E2LogH5 q11EdgeS004G004082E2LogH6_exact hBridge32
theorem q11EdgeS004G004082E2LogH4_exact : hsum (q11EdgeS004G004082E2LogY ^ 2) 4 2 = q11EdgeS004G004082E2LogH4 := by
  have hBridge1 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt2 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge6 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge8 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E2LogH4 = N3.frac (147193313687116226616980) (1312134650297689505402307) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46218967249973958551881 : Int) * (1 : Int) * (3936403950893068516206921 : Int) = (4201724295452178050171 : Int) * 3936403950893068516206921 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH5) = N3.frac (4201724295452178050171) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1312134650297689505402307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3936403950893068516206921 + (4201724295452178050171 : Int) * 9) * (1312134650297689505402307 : Int) = (147193313687116226616980 : Int) * 9 * 3936403950893068516206921 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH5)) = N3.frac (147193313687116226616980) (1312134650297689505402307) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1312134650297689505402307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1312134650297689505402307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147193313687116226616980 : Int) * 1312134650297689505402307 = (147193313687116226616980 : Int) * 1312134650297689505402307 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH5)) = q11EdgeS004G004082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 4 1 q11EdgeS004G004082E2LogH5 q11EdgeS004G004082E2LogH4 q11EdgeS004G004082E2LogH5_exact hBridge32
theorem q11EdgeS004G004082E2LogH3_exact : hsum (q11EdgeS004G004082E2LogY ^ 2) 3 3 = q11EdgeS004G004082E2LogH3 := by
  have hBridge1 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt2 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge6 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge8 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E2LogH3 = N3.frac (5212713882148559569629615863993946321692881542407) (36155644150748638531009626468937173539296339367229) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E2LogH4 = N3.frac (147193313687116226616980) (1312134650297689505402307) := rfl
  have hInt19 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1312134650297689505402307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5165092021535519790144232352705310505613762766747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46218967249973958551881 : Int) * (147193313687116226616980 : Int) * (5165092021535519790144232352705310505613762766747 : Int) = (6803122944719968497911930184090830868445539380 : Int) * 3936403950893068516206921 * 1312134650297689505402307 := rfl
  have hBridge23 : ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH4) = N3.frac (6803122944719968497911930184090830868445539380) (5165092021535519790144232352705310505613762766747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5165092021535519790144232352705310505613762766747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36155644150748638531009626468937173539296339367229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5165092021535519790144232352705310505613762766747 + (6803122944719968497911930184090830868445539380 : Int) * 7) * (36155644150748638531009626468937173539296339367229 : Int) = (5212713882148559569629615863993946321692881542407 : Int) * 7 * 5165092021535519790144232352705310505613762766747 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH4)) = N3.frac (5212713882148559569629615863993946321692881542407) (36155644150748638531009626468937173539296339367229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36155644150748638531009626468937173539296339367229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36155644150748638531009626468937173539296339367229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5212713882148559569629615863993946321692881542407 : Int) * 36155644150748638531009626468937173539296339367229 = (5212713882148559569629615863993946321692881542407 : Int) * 36155644150748638531009626468937173539296339367229 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH4)) = q11EdgeS004G004082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 3 2 q11EdgeS004G004082E2LogH4 q11EdgeS004G004082E2LogH3 q11EdgeS004G004082E2LogH4_exact hBridge32
theorem q11EdgeS004G004082E2LogH2_exact : hsum (q11EdgeS004G004082E2LogY ^ 2) 2 4 = q11EdgeS004G004082E2LogH2 := by
  have hBridge1 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt2 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge6 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge8 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E2LogH2 = N3.frac (20503978820443335440518477257549108027268534412645770776993911268203711392) (101659443201493431174859300046839348819803339353038238945284514214550279935) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E2LogH3 = N3.frac (5212713882148559569629615863993946321692881542407) (36155644150748638531009626468937173539296339367229) := rfl
  have hInt19 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36155644150748638531009626468937173539296339367229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20331888640298686234971860009367869763960667870607647789056902842910055987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46218967249973958551881 : Int) * (5212713882148559569629615863993946321692881542407 : Int) * (20331888640298686234971860009367869763960667870607647789056902842910055987 : Int) = (34418036028929841109323449636247652661573308407624597587401685058731081 : Int) * 3936403950893068516206921 * 36155644150748638531009626468937173539296339367229 := rfl
  have hBridge23 : ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH3) = N3.frac (34418036028929841109323449636247652661573308407624597587401685058731081) (20331888640298686234971860009367869763960667870607647789056902842910055987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20331888640298686234971860009367869763960667870607647789056902842910055987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101659443201493431174859300046839348819803339353038238945284514214550279935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20331888640298686234971860009367869763960667870607647789056902842910055987 + (34418036028929841109323449636247652661573308407624597587401685058731081 : Int) * 5) * (101659443201493431174859300046839348819803339353038238945284514214550279935 : Int) = (20503978820443335440518477257549108027268534412645770776993911268203711392 : Int) * 5 * 20331888640298686234971860009367869763960667870607647789056902842910055987 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH3)) = N3.frac (20503978820443335440518477257549108027268534412645770776993911268203711392) (101659443201493431174859300046839348819803339353038238945284514214550279935) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101659443201493431174859300046839348819803339353038238945284514214550279935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101659443201493431174859300046839348819803339353038238945284514214550279935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20503978820443335440518477257549108027268534412645770776993911268203711392 : Int) * 101659443201493431174859300046839348819803339353038238945284514214550279935 = (20503978820443335440518477257549108027268534412645770776993911268203711392 : Int) * 101659443201493431174859300046839348819803339353038238945284514214550279935 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH3)) = q11EdgeS004G004082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 2 3 q11EdgeS004G004082E2LogH3 q11EdgeS004G004082E2LogH2 q11EdgeS004G004082E2LogH3_exact hBridge32
theorem q11EdgeS004G004082E2LogH1_exact : hsum (q11EdgeS004G004082E2LogY ^ 2) 1 5 = q11EdgeS004G004082E2LogH1 := by
  have hBridge1 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt2 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge6 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge8 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E2LogH1 = N3.frac (134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397) (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E2LogH2 = N3.frac (20503978820443335440518477257549108027268534412645770776993911268203711392) (101659443201493431174859300046839348819803339353038238945284514214550279935) := rfl
  have hInt19 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101659443201493431174859300046839348819803339353038238945284514214550279935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46218967249973958551881 : Int) * (20503978820443335440518477257549108027268534412645770776993911268203711392 : Int) * (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) = (947672725596230197905402173450078463243073152475786025416700557377299449896230095555461982728352 : Int) * 3936403950893068516206921 * 101659443201493431174859300046839348819803339353038238945284514214550279935 := rfl
  have hBridge23 : ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH2) = N3.frac (947672725596230197905402173450078463243073152475786025416700557377299449896230095555461982728352) (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 + (947672725596230197905402173450078463243073152475786025416700557377299449896230095555461982728352 : Int) * 3) * (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) = (134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397 : Int) * 3 * 400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH2)) = N3.frac (134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397) (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397 : Int) * 400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 = (134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397 : Int) * 400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH2)) = q11EdgeS004G004082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 1 4 q11EdgeS004G004082E2LogH2 q11EdgeS004G004082E2LogH1 q11EdgeS004G004082E2LogH2_exact hBridge32
theorem q11EdgeS004G004082E2LogH0_exact : hsum (q11EdgeS004G004082E2LogY ^ 2) 0 6 = q11EdgeS004G004082E2LogH0 := by
  have hBridge1 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt2 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge6 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge8 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E2LogH0 = N3.frac (1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092) (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E2LogH1 = N3.frac (134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397) (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135) := rfl
  have hInt19 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46218967249973958551881 : Int) * (134338550680245642355954999042913262324397843891939230315505561409502479835864991537130123627538397 : Int) * (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) = (6208989074299240195607175674184600984923728102436713981142931313470096924248927891933896821117045820883899652754844074757 : Int) * 3936403950893068516206921 * 400172633863948236474148790608389551583464312218390332870266582556375541157906284324723984934430135 := rfl
  have hBridge23 : ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH1) = N3.frac (6208989074299240195607175674184600984923728102436713981142931313470096924248927891933896821117045820883899652754844074757) (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 + (6208989074299240195607175674184600984923728102436713981142931313470096924248927891933896821117045820883899652754844074757 : Int) * 1) * (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) = (1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092 : Int) * 1 * 1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH1)) = N3.frac (1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092) (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092 : Int) * 1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 = (1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092 : Int) * 1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082E2LogY ^ 2) * q11EdgeS004G004082E2LogH1)) = q11EdgeS004G004082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 0 5 q11EdgeS004G004082E2LogH1 q11EdgeS004G004082E2LogH0 q11EdgeS004G004082E2LogH1_exact hBridge32
theorem q11EdgeS004G004082E2LogP0_exact : (q11EdgeS004G004082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082E2LogP0 := by
  have hBridge1 : q11EdgeS004G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082E2LogP1_exact : (q11EdgeS004G004082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082E2LogP1 := by
  have hBridge1 : q11EdgeS004G004082E2LogP1 = N3.frac (46218967249973958551881) (3936403950893068516206921) := rfl
  have hBridge2 : q11EdgeS004G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt4 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge8 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge10 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46218967249973958551881 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1 * 3936403950893068516206921 := rfl
  have hBridge15 : (q11EdgeS004G004082E2LogP0 * (q11EdgeS004G004082E2LogY ^ 2)) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46218967249973958551881 : Int) * 3936403950893068516206921 = (46218967249973958551881 : Int) * 3936403950893068516206921 := rfl
  have hBridge19 : (q11EdgeS004G004082E2LogP0 * (q11EdgeS004G004082E2LogY ^ 2)) = q11EdgeS004G004082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 0 q11EdgeS004G004082E2LogP0 q11EdgeS004G004082E2LogP1 q11EdgeS004G004082E2LogP0_exact hBridge19
theorem q11EdgeS004G004082E2LogP2_exact : (q11EdgeS004G004082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082E2LogP2 := by
  have hBridge1 : q11EdgeS004G004082E2LogP2 = N3.frac (2136192933654165344824491407951520134568638161) (15495276064606559370432697058115931516841288300241) := rfl
  have hBridge2 : q11EdgeS004G004082E2LogP1 = N3.frac (46218967249973958551881) (3936403950893068516206921) := rfl
  have hBridge3 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt4 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge8 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge10 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge9.trans hBridge8
  have hInt11 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15495276064606559370432697058115931516841288300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46218967249973958551881 : Int) * (46218967249973958551881 : Int) * (15495276064606559370432697058115931516841288300241 : Int) = (2136192933654165344824491407951520134568638161 : Int) * 3936403950893068516206921 * 3936403950893068516206921 := rfl
  have hBridge15 : (q11EdgeS004G004082E2LogP1 * (q11EdgeS004G004082E2LogY ^ 2)) = N3.frac (2136192933654165344824491407951520134568638161) (15495276064606559370432697058115931516841288300241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15495276064606559370432697058115931516841288300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15495276064606559370432697058115931516841288300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2136192933654165344824491407951520134568638161 : Int) * 15495276064606559370432697058115931516841288300241 = (2136192933654165344824491407951520134568638161 : Int) * 15495276064606559370432697058115931516841288300241 := rfl
  have hBridge19 : (q11EdgeS004G004082E2LogP1 * (q11EdgeS004G004082E2LogY ^ 2)) = q11EdgeS004G004082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 1 q11EdgeS004G004082E2LogP1 q11EdgeS004G004082E2LogP2 q11EdgeS004G004082E2LogP1_exact hBridge19
theorem q11EdgeS004G004082E2LogP3_exact : (q11EdgeS004G004082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082E2LogP3 := by
  have hBridge1 : q11EdgeS004G004082E2LogP3 = N3.frac (98732631240187661341074196026102203949182749264707674160885834930841) (60995665920896058704915580028103609291882003611822943367170708528730167961) := rfl
  have hBridge2 : q11EdgeS004G004082E2LogP2 = N3.frac (2136192933654165344824491407951520134568638161) (15495276064606559370432697058115931516841288300241) := rfl
  have hBridge3 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt4 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge8 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge10 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge9.trans hBridge8
  have hInt11 : (15495276064606559370432697058115931516841288300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60995665920896058704915580028103609291882003611822943367170708528730167961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2136192933654165344824491407951520134568638161 : Int) * (46218967249973958551881 : Int) * (60995665920896058704915580028103609291882003611822943367170708528730167961 : Int) = (98732631240187661341074196026102203949182749264707674160885834930841 : Int) * 15495276064606559370432697058115931516841288300241 * 3936403950893068516206921 := rfl
  have hBridge15 : (q11EdgeS004G004082E2LogP2 * (q11EdgeS004G004082E2LogY ^ 2)) = N3.frac (98732631240187661341074196026102203949182749264707674160885834930841) (60995665920896058704915580028103609291882003611822943367170708528730167961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60995665920896058704915580028103609291882003611822943367170708528730167961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60995665920896058704915580028103609291882003611822943367170708528730167961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98732631240187661341074196026102203949182749264707674160885834930841 : Int) * 60995665920896058704915580028103609291882003611822943367170708528730167961 = (98732631240187661341074196026102203949182749264707674160885834930841 : Int) * 60995665920896058704915580028103609291882003611822943367170708528730167961 := rfl
  have hBridge19 : (q11EdgeS004G004082E2LogP2 * (q11EdgeS004G004082E2LogY ^ 2)) = q11EdgeS004G004082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 2 q11EdgeS004G004082E2LogP2 q11EdgeS004G004082E2LogP3 q11EdgeS004G004082E2LogP2_exact hBridge19
theorem q11EdgeS004G004082E2LogP4_exact : (q11EdgeS004G004082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082E2LogP4 := by
  have hBridge1 : q11EdgeS004G004082E2LogP4 = N3.frac (4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921) (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081) := rfl
  have hBridge2 : q11EdgeS004G004082E2LogP3 = N3.frac (98732631240187661341074196026102203949182749264707674160885834930841) (60995665920896058704915580028103609291882003611822943367170708528730167961) := rfl
  have hBridge3 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt4 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge8 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge10 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge9.trans hBridge8
  have hInt11 : (60995665920896058704915580028103609291882003611822943367170708528730167961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98732631240187661341074196026102203949182749264707674160885834930841 : Int) * (46218967249973958551881 : Int) * (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 : Int) = (4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921 : Int) * 60995665920896058704915580028103609291882003611822943367170708528730167961 * 3936403950893068516206921 := rfl
  have hBridge15 : (q11EdgeS004G004082E2LogP3 * (q11EdgeS004G004082E2LogY ^ 2)) = N3.frac (4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921) (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921 : Int) * 240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 = (4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921 : Int) * 240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 := rfl
  have hBridge19 : (q11EdgeS004G004082E2LogP3 * (q11EdgeS004G004082E2LogY ^ 2)) = q11EdgeS004G004082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 3 q11EdgeS004G004082E2LogP3 q11EdgeS004G004082E2LogP4 q11EdgeS004G004082E2LogP3_exact hBridge19
theorem q11EdgeS004G004082E2LogP5_exact : (q11EdgeS004G004082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082E2LogP5 := by
  have hBridge1 : q11EdgeS004G004082E2LogP5 = N3.frac (210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401) (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601) := rfl
  have hBridge2 : q11EdgeS004G004082E2LogP4 = N3.frac (4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921) (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081) := rfl
  have hBridge3 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt4 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge8 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge10 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge9.trans hBridge8
  have hInt11 : (240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4563320249793989262683105640339860383840554776016551373388226965363084328627816506145461921 : Int) * (46218967249973958551881 : Int) * (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 : Int) = (210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401 : Int) * 240103580318368941884489274365033730950078587331034199722159949533825324694743770594834390960658081 * 3936403950893068516206921 := rfl
  have hBridge15 : (q11EdgeS004G004082E2LogP4 * (q11EdgeS004G004082E2LogY ^ 2)) = N3.frac (210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401) (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401 : Int) * 945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 = (210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401 : Int) * 945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 := rfl
  have hBridge19 : (q11EdgeS004G004082E2LogP4 * (q11EdgeS004G004082E2LogY ^ 2)) = q11EdgeS004G004082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 4 q11EdgeS004G004082E2LogP4 q11EdgeS004G004082E2LogP5 q11EdgeS004G004082E2LogP4_exact hBridge19
theorem q11EdgeS004G004082E2LogP6_exact : (q11EdgeS004G004082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082E2LogP6 := by
  have hBridge1 : q11EdgeS004G004082E2LogP6 = N3.frac (9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281) (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521) := rfl
  have hBridge2 : q11EdgeS004G004082E2LogP5 = N3.frac (210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401) (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601) := rfl
  have hBridge3 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hInt4 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge8 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge10 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge9.trans hBridge8
  have hInt11 : (945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210911949176371373511266714427336080792028323666826586151405170959607891234073388966004745032816048358716988423401 : Int) * (46218967249973958551881 : Int) * (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 : Int) = (9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281 : Int) * 945144682188798708602319054755480819893904525510720080084423652736992592823939256253241588389913027204072403794048126778601 * 3936403950893068516206921 := rfl
  have hBridge15 : (q11EdgeS004G004082E2LogP5 * (q11EdgeS004G004082E2LogY ^ 2)) = N3.frac (9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281) (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281 : Int) * 3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 = (9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281 : Int) * 3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 := rfl
  have hBridge19 : (q11EdgeS004G004082E2LogP5 * (q11EdgeS004G004082E2LogY ^ 2)) = q11EdgeS004G004082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2LogY ^ 2) 5 q11EdgeS004G004082E2LogP5 q11EdgeS004G004082E2LogP6 q11EdgeS004G004082E2LogP5_exact hBridge19
def q11EdgeS004G004082E2LogPositive : QI := ⟨((-125167997503 : Rat) / 137438953472), ((-250335995005 : Rat) / 274877906944)⟩
theorem q11EdgeS004G004082E2LogPositive_exact : logPos q11EdgeS004G004082E2LogArgument q11EdgeS004G004082E2LogK = q11EdgeS004G004082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082E2LogArgument q11EdgeS004G004082E2LogK q11EdgeS004G004082E2LogDown q11EdgeS004G004082E2LogUp q11EdgeS004G004082E2LogY q11EdgeS004G004082E2LogH0 q11EdgeS004G004082E2LogP6 q11EdgeS004G004082E2LogPositive
    q11EdgeS004G004082E2LogDown_exact q11EdgeS004G004082E2LogUp_exact q11EdgeS004G004082E2LogY_exact q11EdgeS004G004082E2LogH0_exact q11EdgeS004G004082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E2LogDown = N3.frac (884525657885) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082E2LogUp = N3.frac (442262828943) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G004082E2LogY = N3.frac (-214985969891) (1984037285661) := rfl
  have hBridge7 : q11EdgeS004G004082E2LogH0 = N3.frac (1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092) (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335) := rfl
  have hBridge8 : q11EdgeS004G004082E2LogP6 = N3.frac (9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281) (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (884525657885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884525657884 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1984037285661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984037285660 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-214985969891 : Int) * 1 < (0 : Int) * 1984037285661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214985969890 rfl
  have hBridge16 : q11EdgeS004G004082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082E2LogY) = N3.frac (214985969891) (1984037285661) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-214985969891) (1984037285661))
  have hInt18 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-214985969891 : Int) * (1581450126055630421199472266933319300808097937286970180788515685875124418297481021647336544137638757827671239309501722039092 : Int) * (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 : Int) = (-339989589184313916323013392884016098108218915114555777513614659882130712177981144401018213498318398550174369620839192844508883836978972 : Int) * 1984037285661 * 1575241136981331181003865091259134699823174209184533466807372754561654321373232093755402647316521712006787339656746877964335 := rfl
  have hBridge22 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0) = N3.frac (-339989589184313916323013392884016098108218915114555777513614659882130712177981144401018213498318398550174369620839192844508883836978972) (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-339989589184313916323013392884016098108218915114555777513614659882130712177981144401018213498318398550174369620839192844508883836978972 : Int) * (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 : Int) = (-679979178368627832646026785768032196216437830229111555027229319764261424355962288802036426996636797100348739241678385689017767673957944 : Int) * 1 * 3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) = N3.frac (-679979178368627832646026785768032196216437830229111555027229319764261424355962288802036426996636797100348739241678385689017767673957944) (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7381553702319187577406284300046205978322176115140946647254590084563176455836648475396538469926295855108853987544680456708077045833543563101362982289544133746381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214985969891 : Int) * (9748132471610880533572600140228178399864380091286135498741550933678136496150707094372129556972528394743476837883995829061818079252967281 : Int) * (7381553702319187577406284300046205978322176115140946647254590084563176455836648475396538469926295855108853987544680456708077045833543563101362982289544133746381 : Int) = (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371 : Int) * 1984037285661 * 3720471261133560841220280083597118913551304814961445729365451142442927049469170482699581313998276300818607525666323797056382947954163288067270897521 := rfl
  have hBridge32 : ((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) = N3.frac (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371) (7381553702319187577406284300046205978322176115140946647254590084563176455836648475396538469926295855108853987544680456708077045833543563101362982289544133746381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1984037285661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-214985969891 : Int) * (-214985969891 : Int) * (3936403950893068516206921 : Int) = (46218967249973958551881 : Int) * 1984037285661 * 1984037285661 := rfl
  have hBridge37 : (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) = N3.frac (46218967249973958551881) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082E2LogY ^ 2) = (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogY) := pow_two q11EdgeS004G004082E2LogY
  have hBridge39 : (q11EdgeS004G004082E2LogY ^ 2) = N3.frac (46218967249973958551881) (3936403950893068516206921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3936403950893068516206921 - (46218967249973958551881 : Int) * 1) * (3936403950893068516206921 : Int) = (3890184983643094557655040 : Int) * 1 * 3936403950893068516206921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2)) = N3.frac (3890184983643094557655040) (3936403950893068516206921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7381553702319187577406284300046205978322176115140946647254590084563176455836648475396538469926295855108853987544680456708077045833543563101362982289544133746381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3936403950893068516206921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7294883789099531250585427854767638532947679227251139270306707827356730835148941889082911136235600902266480615700600742142633052166294034160769193922702805565440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3890184983643094557655040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371 : Int) * 3936403950893068516206921 * (7294883789099531250585427854767638532947679227251139270306707827356730835148941889082911136235600902266480615700600742142633052166294034160769193922702805565440 : Int) = (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371 : Int) * 7381553702319187577406284300046205978322176115140946647254590084563176455836648475396538469926295855108853987544680456708077045833543563101362982289544133746381 * (3890184983643094557655040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))) = N3.frac (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371) (7294883789099531250585427854767638532947679227251139270306707827356730835148941889082911136235600902266480615700600742142633052166294034160769193922702805565440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7294883789099531250585427854767638532947679227251139270306707827356730835148941889082911136235600902266480615700600742142633052166294034160769193922702805565440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371 : Int) * (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) = (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371 : Int) * 1 * 7294883789099531250585427854767638532947679227251139270306707827356730835148941889082911136235600902266480615700600742142633052166294034160769193922702805565440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2)))) = N3.frac (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371) (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G004082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G004082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G004082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G004082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((442262828943 : Int) * 1099511627776 - (884525657885 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G004082E2LogUp - q11EdgeS004G004082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (884525657885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (884525657885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (884525657885 : Int) = (1 : Int) * 1099511627776 * (884525657885 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082E2LogUp - q11EdgeS004G004082E2LogDown) / q11EdgeS004G004082E2LogDown) = N3.frac (1) (884525657885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-679979178368627832646026785768032196216437830229111555027229319764261424355962288802036426996636797100348739241678385689017767673957944 : Int) * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 - (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371 : Int) * 3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435) * (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) = (-793573436665977314254941461077411541112942423733572678124054459800196983873018455138274309139971088928228506795181870165292127623288573029814614366783540027699 : Int) * 3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) = N3.frac (-793573436665977314254941461077411541112942423733572678124054459800196983873018455138274309139971088928228506795181870165292127623288573029814614366783540027699) (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-793573436665977314254941461077411541112942423733572678124054459800196983873018455138274309139971088928228506795181870165292127623288573029814614366783540027699 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720) * (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 : Int) = (-316790342534005423289810889744199713724979739961882568633871626926495506968439008389981130349639743390253313057645003075648762919329349688219037546180774496035638289279794371 : Int) * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) + ((q11EdgeS004G004082E2LogK : Rat) * L2.hi)) = N3.frac (-316790342534005423289810889744199713724979739961882568633871626926495506968439008389981130349639743390253313057645003075648762919329349688219037546180774496035638289279794371) (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-679979178368627832646026785768032196216437830229111555027229319764261424355962288802036426996636797100348739241678385689017767673957944 : Int) * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 + (2095711714035216174658637028409677539343020176788620957798197337418370790646444152789046740484847158586463674137984615457453604363997875645474136371 : Int) * 3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435) * (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) = (-793573436661785890826871028728094267056123068654886637770477217884600589198181713556981420834392995447258812478008942817016158392373665821086618615492591754957 : Int) * 3125337149677987803589411980811605666608748574655621995747114079503149395651118381397040936436005423009719106581431339201695226564900435 * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) = N3.frac (-793573436661785890826871028728094267056123068654886637770477217884600589198181713556981420834392995447258812478008942817016158392373665821086618615492591754957) (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (884525657885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (729488378909953125058542785476763853294767922725113927030670782735673083514894188908291113623560090226648061570060074214263305216629403416076919392270280556544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-793573436661785890826871028728094267056123068654886637770477217884600589198181713556981420834392995447258812478008942817016158392373665821086618615492591754957 : Int) * 884525657885 + (1 : Int) * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720) * (729488378909953125058542785476763853294767922725113927030670782735673083514894188908291113623560090226648061570060074214263305216629403416076919392270280556544 : Int) = (-158714687331532455476544306099820244769005210925196876982485382105118439643442212550756874928416662718978852174631729435416220956923940639671958252491905435177 : Int) * 3647441894549765625292713927383819266473839613625569635153353913678365417574470944541455568117800451133240307850300371071316526083147017080384596961351402782720 * 884525657885 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) + ((q11EdgeS004G004082E2LogUp - q11EdgeS004G004082E2LogDown) / q11EdgeS004G004082E2LogDown)) = N3.frac (-158714687331532455476544306099820244769005210925196876982485382105118439643442212550756874928416662718978852174631729435416220956923940639671958252491905435177) (729488378909953125058542785476763853294767922725113927030670782735673083514894188908291113623560090226648061570060074214263305216629403416076919392270280556544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (729488378909953125058542785476763853294767922725113927030670782735673083514894188908291113623560090226648061570060074214263305216629403416076919392270280556544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-158714687331532455476544306099820244769005210925196876982485382105118439643442212550756874928416662718978852174631729435416220956923940639671958252491905435177 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 729488378909953125058542785476763853294767922725113927030670782735673083514894188908291113623560090226648061570060074214263305216629403416076919392270280556544) * (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 : Int) = (-316790342533212439578962332036140394906581351763509526290913044154409329591600253135410331483800524651899993747443260575406123077627921255513526488288245974603297228931154749 : Int) * 729488378909953125058542785476763853294767922725113927030670782735673083514894188908291113623560090226648061570060074214263305216629403416076919392270280556544 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) + ((q11EdgeS004G004082E2LogUp - q11EdgeS004G004082E2LogDown) / q11EdgeS004G004082E2LogDown)) + ((q11EdgeS004G004082E2LogK : Rat) * L2.lo)) = N3.frac (-316790342533212439578962332036140394906581351763509526290913044154409329591600253135410331483800524651899993747443260575406123077627921255513526488288245974603297228931154749) (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1001343980024 : Int) * 347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 ≤ (-316790342534005423289810889744199713724979739961882568633871626926495506968439008389981130349639743390253313057645003075648762919329349688219037546180774496035638289279794371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238568611610558733953811013765892713579200113278203439612952031924429355334250076196726002152011395883705108803591707894905694790087137864114063669130213646821320435227951104 rfl
  have hInt115 : (-316790342534005423289810889744199713724979739961882568633871626926495506968439008389981130349639743390253313057645003075648762919329349688219037546180774496035638289279794371 : Int) * 1099511627776 < ((-1001343980024 : Int)+1) * 347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109278553931067779078407340209767540562973616964103234882111169376989465769272314601981537226898711836978972068972643289111155307869235072171393652165658353178679564772048895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) + ((q11EdgeS004G004082E2LogK : Rat) * L2.hi))) = N3.frac (-1001343980024) 1099511627776 := root129_rdn_cert (-1001343980024 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1001343980020 : Int)-1) * 347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 < (-316790342533212439578962332036140394906581351763509526290913044154409329591600253135410331483800524651899993747443260575406123077627921255513526488288245974603297228931154749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66921925700629790667329379821872696400570703935047611614265730977618443058495229016177419322260229294264245579283661655303685924622957964639498373822419961155921287657291775 rfl
  have hInt119 : (-316790342533212439578962332036140394906581351763509526290913044154409329591600253135410331483800524651899993747443260575406123077627921255513526488288245974603297228931154749 : Int) * 1099511627776 ≤ (-1001343980020 : Int) * 347847165541626513032218353975660254142173730242306674495063201301418821103522390798707539378910107720684080872564351184016850097956372936285457321295872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280925239840996722364888974153787557741603026307259062880797470323800378045027161782530120056649878426419835293280689528713164173333414971645958947473452038844078712342708224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) + ((q11EdgeS004G004082E2LogUp - q11EdgeS004G004082E2LogDown) / q11EdgeS004G004082E2LogDown)) + ((q11EdgeS004G004082E2LogK : Rat) * L2.lo))) = N3.frac (-1001343980020) 1099511627776 := root129_rup_cert (-1001343980020 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082E2LogPositive.lo = N3.frac (-125167997503) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G004082E2LogPositive.hi = N3.frac (-250335995005) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1001343980024 : Int) * 137438953472 = (-125167997503 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) + ((q11EdgeS004G004082E2LogK : Rat) * L2.hi))) = q11EdgeS004G004082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1001343980020 : Int) * 274877906944 = (-250335995005 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082E2LogY * q11EdgeS004G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082E2LogY) * q11EdgeS004G004082E2LogP6) / ((1 : Rat) - (q11EdgeS004G004082E2LogY ^ 2))))) + ((q11EdgeS004G004082E2LogUp - q11EdgeS004G004082E2LogDown) / q11EdgeS004G004082E2LogDown)) + ((q11EdgeS004G004082E2LogK : Rat) * L2.lo))) = q11EdgeS004G004082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082E2LogValue : QI := ⟨((-125167997503 : Rat) / 137438953472), ((-250335995005 : Rat) / 274877906944)⟩
theorem q11EdgeS004G004082E2LogValue_exact : logI q11EdgeS004G004082E2LogArgument = q11EdgeS004G004082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082E2LogArgument q11EdgeS004G004082E2LogK q11EdgeS004G004082E2LogPositive q11EdgeS004G004082E2LogValue q11EdgeS004G004082E2LogK_exact q11EdgeS004G004082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E2LogArgument = N3.frac (45683546629266818207234119065737794752001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (45683546629266818207234119065737794752001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45683546629266818207234119065737794752000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082E2LogPositive.lo = N3.frac (-125167997503) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G004082E2LogPositive.hi = N3.frac (-250335995005) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G004082E2LogValue.lo = N3.frac (-125167997503) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G004082E2LogValue.hi = N3.frac (-250335995005) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-125167997503 : Int) * 137438953472 = (-125167997503 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G004082E2LogPositive.lo = q11EdgeS004G004082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-250335995005 : Int) * 274877906944 = (-250335995005 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G004082E2LogPositive.hi = q11EdgeS004G004082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082E2AtanMagnitude : Rat := ((74303916997216405249 : Rat) / 200405774737500000000)
def q11EdgeS004G004082E2AtanReduced : Rat := ((74303916997216405249 : Rat) / 200405774737500000000)
def q11EdgeS004G004082E2AtanRatio : Rat := ((96809893251365620996 : Rat) / 875927015947216405249)
def q11EdgeS004G004082E2AtanDown : Rat := ((121521087231 : Rat) / 1099511627776)
def q11EdgeS004G004082E2AtanUp : Rat := ((474691747 : Rat) / 4294967296)
def q11EdgeS004G004082E2AtanIndex : Nat := 1
theorem q11EdgeS004G004082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082E2AtanArgument = q11EdgeS004G004082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082E2AtanArgument = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (74303916997216405249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74303916997216405249 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082E2AtanMagnitude = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74303916997216405249 : Int) * 200405774737500000000 = (74303916997216405249 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082E2AtanArgument = q11EdgeS004G004082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082E2AtanMagnitude = q11EdgeS004G004082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G004082E2AtanMagnitude = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (74303916997216405249 : Int) * 1 ≤ (1 : Int) * 200405774737500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126101857740283594751 rfl
  have hBridge6 : q11EdgeS004G004082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082E2AtanReduced = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74303916997216405249 : Int) * 200405774737500000000 = (74303916997216405249 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082E2AtanMagnitude = q11EdgeS004G004082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082E2AtanIndex_exact : atIdx q11EdgeS004G004082E2AtanReduced = q11EdgeS004G004082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G004082E2AtanReduced = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt12 : (1 : Int) * 200405774737500000000 ≤ (74303916997216405249 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394025561240231241992 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (74303916997216405249 : Int) * 8 < (3 : Int) * 200405774737500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6785988234768758007 rfl
  have hBridge25 : q11EdgeS004G004082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082E2AtanIndex]
theorem q11EdgeS004G004082E2AtanRatio_exact : (q11EdgeS004G004082E2AtanReduced - (q11EdgeS004G004082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082E2AtanReduced * ((q11EdgeS004G004082E2AtanIndex : Rat) / 4)) = q11EdgeS004G004082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G004082E2AtanReduced = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74303916997216405249 : Int) * 4 - (1 : Int) * 200405774737500000000) * (200405774737500000000 : Int) = (24202473312841405249 : Int) * 200405774737500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082E2AtanReduced - ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (24202473312841405249) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (801623098950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74303916997216405249 : Int) * (1 : Int) * (801623098950000000000 : Int) = (74303916997216405249 : Int) * 200405774737500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082E2AtanReduced * ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (74303916997216405249) (801623098950000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (801623098950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (801623098950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 801623098950000000000 + (74303916997216405249 : Int) * 1) * (801623098950000000000 : Int) = (875927015947216405249 : Int) * 1 * 801623098950000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082E2AtanReduced * ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (875927015947216405249) (801623098950000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (801623098950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (875927015947216405249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (875927015947216405249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24202473312841405249 : Int) * 801623098950000000000 * (875927015947216405249 : Int) = (96809893251365620996 : Int) * 200405774737500000000 * (875927015947216405249 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082E2AtanReduced - ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082E2AtanReduced * ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (96809893251365620996) (875927015947216405249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082E2AtanRatio = N3.frac (96809893251365620996) (875927015947216405249) := rfl
  have hInt35 : (875927015947216405249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (875927015947216405249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (96809893251365620996 : Int) * 875927015947216405249 = (96809893251365620996 : Int) * 875927015947216405249 := rfl
  have hBridge38 : ((q11EdgeS004G004082E2AtanReduced - ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082E2AtanReduced * ((q11EdgeS004G004082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082E2AtanDown_exact : rdn q11EdgeS004G004082E2AtanRatio = q11EdgeS004G004082E2AtanDown := by
  have hBridge1 : q11EdgeS004G004082E2AtanRatio = N3.frac (96809893251365620996) (875927015947216405249) := rfl
  have hInt2 : 0 < (875927015947216405249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121521087231 : Int) * 875927015947216405249 ≤ (96809893251365620996 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718598202339067109377 rfl
  have hInt4 : (96809893251365620996 : Int) * 1099511627776 < ((121521087231 : Int)+1) * 875927015947216405249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157328813608149295871 rfl
  have hBridge5 : (rdn q11EdgeS004G004082E2AtanRatio) = N3.frac (121521087231) 1099511627776 := root129_rdn_cert (121521087231 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121521087231 : Int) * 1099511627776 = (121521087231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082E2AtanRatio) = q11EdgeS004G004082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082E2AtanUp_exact : rup q11EdgeS004G004082E2AtanRatio = q11EdgeS004G004082E2AtanUp := by
  have hBridge1 : q11EdgeS004G004082E2AtanRatio = N3.frac (96809893251365620996) (875927015947216405249) := rfl
  have hInt2 : 0 < (875927015947216405249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121521087232 : Int)-1) * 875927015947216405249 < (96809893251365620996 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718598202339067109376 rfl
  have hInt4 : (96809893251365620996 : Int) * 1099511627776 ≤ (121521087232 : Int) * 875927015947216405249 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157328813608149295872 rfl
  have hBridge5 : (rup q11EdgeS004G004082E2AtanRatio) = N3.frac (121521087232) 1099511627776 := root129_rup_cert (121521087232 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082E2AtanUp = N3.frac (474691747) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121521087232 : Int) * 4294967296 = (474691747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082E2AtanRatio) = q11EdgeS004G004082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082E2AtanH0 : Rat := ((990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G004082E2AtanH1 : Rat := ((816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G004082E2AtanH2 : Rat := ((134871349253753455349703043856135911153370588071471539525801470002536166877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G004082E2AtanH3 : Rat := ((15925305109459415632155961565968739296123726343175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G004082E2AtanH4 : Rat := ((13165277643984682120541687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082E2AtanP1 : Rat := ((14767374641804311247361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082E2AtanP2 : Rat := ((218075353811405009917146735727433407729464321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082E2AtanP3 : Rat := ((3220400449877045499873568785331653659595306190327632107855854906881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082E2AtanP4 : Rat := ((47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082E2AtanP5 : Rat := ((702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082E2AtanP6 : Rat := ((10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082E2AtanH6_exact : hsum (-q11EdgeS004G004082E2AtanDown ^ 2) 6 0 = q11EdgeS004G004082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge8 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (-14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082E2AtanH5_exact : hsum (-q11EdgeS004G004082E2AtanDown ^ 2) 5 1 = q11EdgeS004G004082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge8 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (-14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14767374641804311247361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH6)) = q11EdgeS004G004082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E2AtanDown ^ 2) 5 0 q11EdgeS004G004082E2AtanH6 q11EdgeS004G004082E2AtanH5 q11EdgeS004G004082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_df83862a2d1e5316 : q11EdgeS004G004082E2AtanH4 = N3.frac (13165277643984682120541687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanH4_exact : hsum (-q11EdgeS004G004082E2AtanDown ^ 2) 4 2 = q11EdgeS004G004082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge8 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (-14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E2AtanH4 = N3.frac (13165277643984682120541687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df83862a2d1e5316
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14767374641804311247361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14767374641804311247361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH5) = N3.frac (-14767374641804311247361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14767374641804311247361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165277643984682120541687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH5)) = N3.frac (13165277643984682120541687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165277643984682120541687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165277643984682120541687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH5)) = q11EdgeS004G004082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E2AtanDown ^ 2) 4 1 q11EdgeS004G004082E2AtanH5 q11EdgeS004G004082E2AtanH4 q11EdgeS004G004082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07f038cb662714a8 : q11EdgeS004G004082E2AtanH3 = N3.frac (15925305109459415632155961565968739296123726343175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanH3_exact : hsum (-q11EdgeS004G004082E2AtanDown ^ 2) 3 3 = q11EdgeS004G004082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge8 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (-14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E2AtanH3 = N3.frac (15925305109459415632155961565968739296123726343175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07f038cb662714a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E2AtanH4 = N3.frac (13165277643984682120541687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df83862a2d1e5316
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14767374641804311247361 : Int) * (13165277643984682120541687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21601843025788066869224513415767702870218804223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH4) = N3.frac (-21601843025788066869224513415767702870218804223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21601843025788066869224513415767702870218804223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15925305109459415632155961565968739296123726343175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH4)) = N3.frac (15925305109459415632155961565968739296123726343175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15925305109459415632155961565968739296123726343175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15925305109459415632155961565968739296123726343175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH4)) = q11EdgeS004G004082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E2AtanDown ^ 2) 3 2 q11EdgeS004G004082E2AtanH4 q11EdgeS004G004082E2AtanH3 q11EdgeS004G004082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_42861858f3410d59 : q11EdgeS004G004082E2AtanH2 = N3.frac (134871349253753455349703043856135911153370588071471539525801470002536166877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanH2_exact : hsum (-q11EdgeS004G004082E2AtanDown ^ 2) 2 4 = q11EdgeS004G004082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge8 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (-14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E2AtanH2 = N3.frac (134871349253753455349703043856135911153370588071471539525801470002536166877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42861858f3410d59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E2AtanH3 = N3.frac (15925305109459415632155961565968739296123726343175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07f038cb662714a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14767374641804311247361 : Int) * (15925305109459415632155961565968739296123726343175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-235174946836427605642172740213762913069134397590224049912441499399111175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH3) = N3.frac (-235174946836427605642172740213762913069134397590224049912441499399111175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-235174946836427605642172740213762913069134397590224049912441499399111175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134871349253753455349703043856135911153370588071471539525801470002536166877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH3)) = N3.frac (134871349253753455349703043856135911153370588071471539525801470002536166877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134871349253753455349703043856135911153370588071471539525801470002536166877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134871349253753455349703043856135911153370588071471539525801470002536166877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH3)) = q11EdgeS004G004082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E2AtanDown ^ 2) 2 3 q11EdgeS004G004082E2AtanH3 q11EdgeS004G004082E2AtanH2 q11EdgeS004G004082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3d675b257df541fa : q11EdgeS004G004082E2AtanH1 = N3.frac (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanH1_exact : hsum (-q11EdgeS004G004082E2AtanDown ^ 2) 1 5 = q11EdgeS004G004082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge8 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (-14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E2AtanH1 = N3.frac (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d675b257df541fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E2AtanH2 = N3.frac (134871349253753455349703043856135911153370588071471539525801470002536166877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42861858f3410d59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14767374641804311247361 : Int) * (134871349253753455349703043856135911153370588071471539525801470002536166877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1991695742875811593748878034905095780280581046095219678217805174690783191205741254371355521861597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH2) = N3.frac (-1991695742875811593748878034905095780280581046095219678217805174690783191205741254371355521861597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1991695742875811593748878034905095780280581046095219678217805174690783191205741254371355521861597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH2)) = N3.frac (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH2)) = q11EdgeS004G004082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E2AtanDown ^ 2) 1 4 q11EdgeS004G004082E2AtanH2 q11EdgeS004G004082E2AtanH1 q11EdgeS004G004082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_79b782d97c07d88d : q11EdgeS004G004082E2AtanH0 = N3.frac (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanH0_exact : hsum (-q11EdgeS004G004082E2AtanDown ^ 2) 0 6 = q11EdgeS004G004082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge8 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (-14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E2AtanH0 = N3.frac (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79b782d97c07d88d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E2AtanH1 = N3.frac (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d675b257df541fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14767374641804311247361 : Int) * (816379921600922946940836722770562276781199497969025657394957603487482244851929387995726336904996969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4018596050775887067304138156888793677003511622839646397592635015884109949152287644105644890264336885321906856430104749603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH1) = N3.frac (-4018596050775887067304138156888793677003511622839646397592635015884109949152287644105644890264336885321906856430104749603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4018596050775887067304138156888793677003511622839646397592635015884109949152287644105644890264336885321906856430104749603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH1)) = N3.frac (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082E2AtanDown ^ 2)) * q11EdgeS004G004082E2AtanH1)) = q11EdgeS004G004082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E2AtanDown ^ 2) 0 5 q11EdgeS004G004082E2AtanH1 q11EdgeS004G004082E2AtanH0 q11EdgeS004G004082E2AtanH1_exact hBridge33
theorem q11EdgeS004G004082E2AtanP0_exact : (q11EdgeS004G004082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e04b42b4e280b163 : q11EdgeS004G004082E2AtanP1 = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanP1_exact : (q11EdgeS004G004082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G004082E2AtanP1 = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e04b42b4e280b163
  have hBridge2 : q11EdgeS004G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge10 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14767374641804311247361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E2AtanP0 * (q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14767374641804311247361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14767374641804311247361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E2AtanP0 * (q11EdgeS004G004082E2AtanDown ^ 2)) = q11EdgeS004G004082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2AtanDown ^ 2) 0 q11EdgeS004G004082E2AtanP0 q11EdgeS004G004082E2AtanP1 q11EdgeS004G004082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_081d7c35cbd8b900 : q11EdgeS004G004082E2AtanP2 = N3.frac (218075353811405009917146735727433407729464321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanP2_exact : (q11EdgeS004G004082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G004082E2AtanP2 = N3.frac (218075353811405009917146735727433407729464321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_081d7c35cbd8b900
  have hBridge2 : q11EdgeS004G004082E2AtanP1 = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e04b42b4e280b163
  have hBridge3 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge10 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14767374641804311247361 : Int) * (14767374641804311247361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (218075353811405009917146735727433407729464321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E2AtanP1 * (q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (218075353811405009917146735727433407729464321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218075353811405009917146735727433407729464321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (218075353811405009917146735727433407729464321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E2AtanP1 * (q11EdgeS004G004082E2AtanDown ^ 2)) = q11EdgeS004G004082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2AtanDown ^ 2) 1 q11EdgeS004G004082E2AtanP1 q11EdgeS004G004082E2AtanP2 q11EdgeS004G004082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a6c8e7bb1c23066 : q11EdgeS004G004082E2AtanP3 = N3.frac (3220400449877045499873568785331653659595306190327632107855854906881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanP3_exact : (q11EdgeS004G004082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G004082E2AtanP3 = N3.frac (3220400449877045499873568785331653659595306190327632107855854906881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a6c8e7bb1c23066
  have hBridge2 : q11EdgeS004G004082E2AtanP2 = N3.frac (218075353811405009917146735727433407729464321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_081d7c35cbd8b900
  have hBridge3 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge10 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218075353811405009917146735727433407729464321 : Int) * (14767374641804311247361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3220400449877045499873568785331653659595306190327632107855854906881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E2AtanP2 * (q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (3220400449877045499873568785331653659595306190327632107855854906881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3220400449877045499873568785331653659595306190327632107855854906881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3220400449877045499873568785331653659595306190327632107855854906881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E2AtanP2 * (q11EdgeS004G004082E2AtanDown ^ 2)) = q11EdgeS004G004082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2AtanDown ^ 2) 2 q11EdgeS004G004082E2AtanP2 q11EdgeS004G004082E2AtanP3 q11EdgeS004G004082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bbc30c0129d909fb : q11EdgeS004G004082E2AtanP4 = N3.frac (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanP4_exact : (q11EdgeS004G004082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G004082E2AtanP4 = N3.frac (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbc30c0129d909fb
  have hBridge2 : q11EdgeS004G004082E2AtanP3 = N3.frac (3220400449877045499873568785331653659595306190327632107855854906881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a6c8e7bb1c23066
  have hBridge3 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge10 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3220400449877045499873568785331653659595306190327632107855854906881 : Int) * (14767374641804311247361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E2AtanP3 * (q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E2AtanP3 * (q11EdgeS004G004082E2AtanDown ^ 2)) = q11EdgeS004G004082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2AtanDown ^ 2) 3 q11EdgeS004G004082E2AtanP3 q11EdgeS004G004082E2AtanP4 q11EdgeS004G004082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd75c07b4e6ee087 : q11EdgeS004G004082E2AtanP5 = N3.frac (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanP5_exact : (q11EdgeS004G004082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G004082E2AtanP5 = N3.frac (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd75c07b4e6ee087
  have hBridge2 : q11EdgeS004G004082E2AtanP4 = N3.frac (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbc30c0129d909fb
  have hBridge3 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge10 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47556859939969477585678640411760496904827306952700535079531071289184952152061489611991041 : Int) * (14767374641804311247361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E2AtanP4 * (q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E2AtanP4 * (q11EdgeS004G004082E2AtanDown ^ 2)) = q11EdgeS004G004082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2AtanDown ^ 2) 4 q11EdgeS004G004082E2AtanP4 q11EdgeS004G004082E2AtanP5 q11EdgeS004G004082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e91572c483e240d8 : q11EdgeS004G004082E2AtanP6 = N3.frac (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanP6_exact : (q11EdgeS004G004082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G004082E2AtanP6 = N3.frac (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e91572c483e240d8
  have hBridge2 : q11EdgeS004G004082E2AtanP5 = N3.frac (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd75c07b4e6ee087
  have hBridge3 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121521087231 : Int) * (121521087231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14767374641804311247361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E2AtanDown ^ 2) = (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanDown) := pow_two q11EdgeS004G004082E2AtanDown
  have hBridge10 : (q11EdgeS004G004082E2AtanDown ^ 2) = N3.frac (14767374641804311247361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (702289967521344562951657881289194478177183431097139699158019055524782813256712180783257106439983539089466892801 : Int) * (14767374641804311247361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E2AtanP5 * (q11EdgeS004G004082E2AtanDown ^ 2)) = N3.frac (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E2AtanP5 * (q11EdgeS004G004082E2AtanDown ^ 2)) = q11EdgeS004G004082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E2AtanDown ^ 2) 5 q11EdgeS004G004082E2AtanP5 q11EdgeS004G004082E2AtanP6 q11EdgeS004G004082E2AtanP5_exact hBridge19
def q11EdgeS004G004082E2AtanSeries : QI := ⟨((1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361 : Rat) / (5005 * 2 ^ 520)), ((1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G004082E2AtanShifted : QI := ⟨((581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Rat) / (477313995361328125 * 2 ^ 520)), ((581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G004082E2AtanPositive : QI := ⟨((581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Rat) / (477313995361328125 * 2 ^ 520)), ((581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G004082E2AtanValue : QI := ⟨((97596691529 : Rat) / 274877906944), ((195193383059 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2ba76e899296ba67 : q11EdgeS004G004082E2AtanSeries.lo = N3.frac (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87fa88e4e4a2c764 : q11EdgeS004G004082E2AtanSeries.hi = N3.frac (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanSeries_exact : atser q11EdgeS004G004082E2AtanRatio = q11EdgeS004G004082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082E2AtanRatio q11EdgeS004G004082E2AtanDown q11EdgeS004G004082E2AtanUp q11EdgeS004G004082E2AtanH0 q11EdgeS004G004082E2AtanP6 q11EdgeS004G004082E2AtanSeries
    q11EdgeS004G004082E2AtanDown_exact q11EdgeS004G004082E2AtanUp_exact q11EdgeS004G004082E2AtanH0_exact q11EdgeS004G004082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E2AtanDown = N3.frac (121521087231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082E2AtanUp = N3.frac (474691747) (4294967296) := rfl
  have hBridge6 : q11EdgeS004G004082E2AtanH0 = N3.frac (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79b782d97c07d88d
  have hBridge7 : q11EdgeS004G004082E2AtanP6 = N3.frac (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e91572c483e240d8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121521087231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121521087231 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (121521087231 : Int) * (990147607012683919950224743064270777939933218616411406042211217252265224527331572288307816122588728217500814353077680200157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (120323813723354269959702282179967811445442855137799523601838909799839214482133660739707836404412213031256267601813889608922400336895267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanH0) = N3.frac (120323813723354269959702282179967811445442855137799523601838909799839214482133660739707836404412213031256267601813889608922400336895267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121521087231 : Int) * (10370979057568277044941749527877362262793604978702875500015941880540507251514755264513599411856394760872336329367909278166285181148161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1260292650725628765516741251690938005807129216365908030867970015155789163140312631382573592913991243381138568735888050484139385221528309616232191 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanP6) = N3.frac (1260292650725628765516741251690938005807129216365908030867970015155789163140312631382573592913991243381138568735888050484139385221528309616232191) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1260292650725628765516741251690938005807129216365908030867970015155789163140312631382573592913991243381138568735888050484139385221528309616232191 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1260292650725628765516741251690938005807129216365908030867970015155789163140312631382573592913991243381138568735888050484139385221528309616232191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanP6) / (13 : Rat)) = N3.frac (1260292650725628765516741251690938005807129216365908030867970015155789163140312631382573592913991243381138568735888050484139385221528309616232191) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((120323813723354269959702282179967811445442855137799523601838909799839214482133660739707836404412213031256267601813889608922400336895267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1260292650725628765516741251690938005807129216365908030867970015155789163140312631382573592913991243381138568735888050484139385221528309616232191 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanH0) - ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanP6) / (13 : Rat))) = N3.frac (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((120323813723354269959702282179967811445442855137799523601838909799839214482133660739707836404412213031256267601813889608922400336895267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1260292650725628765516741251690938005807129216365908030867970015155789163140312631382573592913991243381138568735888050484139385221528309616232191 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1891013346621117558008575243472258214399321821687626240141396619261947013200568619689722553854383933376887397362238602846332002577377101490130417992550780290431 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanH0) + ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanP6) / (13 : Rat))) = N3.frac (1891013346621117558008575243472258214399321821687626240141396619261947013200568619689722553854383933376887397362238602846332002577377101490130417992550780290431) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((474691747 : Int) * 1099511627776 - (121521087231 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G004082E2AtanUp - q11EdgeS004G004082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1891013346621117558008575243472258214399321821687626240141396619261947013200568619689722553854383933376887397362238602846332002577377101490130417992550780290431 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanH0) + ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G004082E2AtanUp - q11EdgeS004G004082E2AtanDown)) = N3.frac (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082E2AtanSeries.lo = N3.frac (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ba76e899296ba67
  have hBridge52 : q11EdgeS004G004082E2AtanSeries.hi = N3.frac (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87fa88e4e4a2c764
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanH0) - ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanP6) / (13 : Rat))) = q11EdgeS004G004082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanH0) + ((q11EdgeS004G004082E2AtanDown * q11EdgeS004G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G004082E2AtanUp - q11EdgeS004G004082E2AtanDown)) = q11EdgeS004G004082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b1d93f3334e0455 : q11EdgeS004G004082E2AtanShifted.lo = N3.frac (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8005cb466771aea1 : q11EdgeS004G004082E2AtanShifted.hi = N3.frac (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanShifted_exact : atanS q11EdgeS004G004082E2AtanReduced = q11EdgeS004G004082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082E2AtanReduced q11EdgeS004G004082E2AtanRatio q11EdgeS004G004082E2AtanIndex q11EdgeS004G004082E2AtanSeries q11EdgeS004G004082E2AtanShifted
    q11EdgeS004G004082E2AtanIndex_exact q11EdgeS004G004082E2AtanRatio_exact q11EdgeS004G004082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082E2AtanSeries.lo = N3.frac (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ba76e899296ba67
  have hBridge9 : q11EdgeS004G004082E2AtanSeries.hi = N3.frac (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87fa88e4e4a2c764
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1891013346620147132667516509322810323635519799423154750644794870078178676288898662034104513128219351710343624104835126148405368778504314163509841194146281503361 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082E2AtanSeries.lo) = N3.frac (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1891013346636741909502906784590323108534436619047897973845434799871997093783493605242515480783086065422720174677893536636594642724968818608405255860508762621311 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082E2AtanSeries.hi) = N3.frac (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082E2AtanShifted.lo = N3.frac (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b1d93f3334e0455
  have hBridge21 : q11EdgeS004G004082E2AtanShifted.hi = N3.frac (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8005cb466771aea1
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082E2AtanSeries.lo) = q11EdgeS004G004082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082E2AtanSeries.hi) = q11EdgeS004G004082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e3955be05b150517 : q11EdgeS004G004082E2AtanPositive.lo = N3.frac (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d10abb066e32e755 : q11EdgeS004G004082E2AtanPositive.hi = N3.frac (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E2AtanPositive_exact : atanP q11EdgeS004G004082E2AtanMagnitude = q11EdgeS004G004082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082E2AtanMagnitude q11EdgeS004G004082E2AtanReduced q11EdgeS004G004082E2AtanShifted q11EdgeS004G004082E2AtanPositive
    q11EdgeS004G004082E2AtanReduced_exact q11EdgeS004G004082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E2AtanMagnitude = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hInt5 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (74303916997216405249 : Int) * 1 ≤ (1 : Int) * 200405774737500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126101857740283594751 rfl
  have hBridge8 : q11EdgeS004G004082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082E2AtanShifted.lo = N3.frac (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b1d93f3334e0455
  have hBridge10 : q11EdgeS004G004082E2AtanShifted.hi = N3.frac (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8005cb466771aea1
  have hBridge11 : q11EdgeS004G004082E2AtanPositive.lo = N3.frac (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3955be05b150517
  have hBridge12 : q11EdgeS004G004082E2AtanPositive.hi = N3.frac (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d10abb066e32e755
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G004082E2AtanShifted.lo = q11EdgeS004G004082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G004082E2AtanShifted.hi = q11EdgeS004G004082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G004082E2AtanValue_exact : atanI q11EdgeS004G004082E2AtanArgument = q11EdgeS004G004082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082E2AtanArgument q11EdgeS004G004082E2AtanMagnitude q11EdgeS004G004082E2AtanPositive q11EdgeS004G004082E2AtanValue
    q11EdgeS004G004082E2AtanMagnitude_exact q11EdgeS004G004082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E2AtanArgument = N3.frac (74303916997216405249) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (74303916997216405249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74303916997216405249 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082E2AtanPositive.lo = N3.frac (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3955be05b150517
  have hBridge10 : q11EdgeS004G004082E2AtanPositive.hi = N3.frac (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d10abb066e32e755
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (390386766116 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1044124838555534802522348030281269589208886047738617312227024416675605860276418918863571251931053199723415175079188258612856089648660222029504456148283750457341681960784756736 rfl
  have hInt13 : (581697469000028609527240689010628634772806826136418255813878898550268752143350381499663270287342905077095251993728160352441064504931479346081626297026894050067570386506614961 : Int) * 1099511627776 < ((390386766116 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 594207160696484203419253412980943786475543296305936614909362913056509104824120695855505429278061830930603610326655556927257147252555417193686471910198937542658318039215243263 rfl
  have hBridge14 : (rdn q11EdgeS004G004082E2AtanPositive.lo) = N3.frac (390386766116) 1099511627776 := root129_rdn_cert (390386766116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((390386766118 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1145881314400865291141686844190395755962865977360338339775106021011814674693712720713173977040321339870921771685356720076862806843175195183123863354313001414178505175976640511 rfl
  have hInt17 : (581697469001611210775957862353950099933405698619113415368653512261724637178733055985979437287900993594594218360931776545816713192768971920713432691251162288157316195260299087 : Int) * 1099511627776 ≤ (390386766118 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 492450684851153714799914599071817619721563366684215587361281308720300290406826894005902704168793690783097013720487095463250430058040444040067064704169686585821494824023359488 rfl
  have hBridge18 : (rup q11EdgeS004G004082E2AtanPositive.hi) = N3.frac (390386766118) 1099511627776 := root129_rup_cert (390386766118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082E2AtanValue.lo = N3.frac (97596691529) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G004082E2AtanValue.hi = N3.frac (195193383059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (390386766116 : Int) * 274877906944 = (97596691529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082E2AtanPositive.lo) = q11EdgeS004G004082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (390386766118 : Int) * 549755813888 = (195193383059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082E2AtanPositive.hi) = q11EdgeS004G004082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082E2 : EV := ⟨⟨((-60331217013 : Rat) / 549755813888), ((-15082804253 : Rat) / 137438953472)⟩, ⟨((-125167997503 : Rat) / 274877906944), ((-250335995005 : Rat) / 549755813888)⟩, ⟨((97596691529 : Rat) / 274877906944), ((195193383059 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G004082E2AtU_exact : edge q11EdgeS004G004082E2U q11EdgeS004G004082Y = q11EdgeS004G004082E2 := by
  refine q11Edge082_exact q11EdgeS004G004082E2U q11EdgeS004G004082Y q11EdgeS004G004082E2LogArgument q11EdgeS004G004082E2AtanArgument q11EdgeS004G004082E2LogValue q11EdgeS004G004082E2AtanValue q11EdgeS004G004082E2
    q11EdgeS004G004082E2LogArgument_exact q11EdgeS004G004082E2AtanArgument_exact q11EdgeS004G004082E2LogValue_exact q11EdgeS004G004082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E2U = N3.frac (74303916997216405249) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (74303916997216405249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74303916997216405249 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082E2LogValue.lo = N3.frac (-125167997503) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G004082E2LogValue.hi = N3.frac (-250335995005) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-125167997503 : Int) * (274877906944 : Int) = (-125167997503 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.lo) = N3.frac (-125167997503) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-250335995005 : Int) * (549755813888 : Int) = (-250335995005 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.hi) = N3.frac (-250335995005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082E2AtanValue.lo = N3.frac (97596691529) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G004082E2AtanValue.hi = N3.frac (195193383059) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-125167997503 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-400045904447 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.lo) - (1 : Rat)) = N3.frac (-400045904447) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74303916997216405249 : Int) * (-400045904447 : Int) * (92635923447649729816266014720000 : Int) = (-29724977679106253219222283242303 : Int) * 337007526277920005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.lo) - (1 : Rat))) = N3.frac (-29724977679106253219222283242303) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (97596691529 : Int) * (578974521547810811351662592 : Int) = (122243378610537802803984375 : Int) * 67401505255584001 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.lo) = N3.frac (122243378610537802803984375) (578974521547810811351662592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-29724977679106253219222283242303 : Int) * 578974521547810811351662592 + (122243378610537802803984375 : Int) * 92635923447649729816266014720000) * (92635923447649729816266014720000 : Int) = (-10166037101420204770584783242303 : Int) * 92635923447649729816266014720000 * 578974521547810811351662592 := rfl
  have hBridge57 : ((q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.lo)) = N3.frac (-10166037101420204770584783242303) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-250335995005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-800091808893 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.hi) - (1 : Rat)) = N3.frac (-800091808893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (74303916997216405249 : Int) * (-800091808893 : Int) * (185271846895299459632532029440000 : Int) = (-59449955358138202521447350079357 : Int) * 337007526277920005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.hi) - (1 : Rat))) = N3.frac (-59449955358138202521447350079357) (185271846895299459632532029440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (195193383059 : Int) * (1157949043095621622703325184 : Int) = (244486757222328141700078125 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.hi) = N3.frac (244486757222328141700078125) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-59449955358138202521447350079357 : Int) * 1157949043095621622703325184 + (244486757222328141700078125 : Int) * 185271846895299459632532029440000) * (185271846895299459632532029440000 : Int) = (-20332074202565699849434850079357 : Int) * 185271846895299459632532029440000 * 1157949043095621622703325184 := rfl
  have hBridge77 : ((q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.hi)) = N3.frac (-20332074202565699849434850079357) (185271846895299459632532029440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92635923447649729816266014720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-120662434026 : Int) * 92635923447649729816266014720000 ≤ (-10166037101420204770584783242303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25883840031007436657246309711872 rfl
  have hInt80 : (-10166037101420204770584783242303 : Int) * 1099511627776 < ((-120662434026 : Int)+1) * 92635923447649729816266014720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66752083416642293159019705008127 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.lo))) = N3.frac (-120662434026) 1099511627776 := root129_rdn_cert (-120662434026 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185271846895299459632532029440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-120662434024 : Int)-1) * 185271846895299459632532029440000 < (-20332074202565699849434850079357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168542333491796621587019850579967 rfl
  have hInt84 : (-20332074202565699849434850079357 : Int) * 1099511627776 ≤ (-120662434024 : Int) * 185271846895299459632532029440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16729513403502838045512178860032 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.hi))) = N3.frac (-120662434024) 1099511627776 := root129_rup_cert (-120662434024 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082E2.g.lo = N3.frac (-60331217013) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-120662434026 : Int) * 549755813888 = (-60331217013 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.lo))) = q11EdgeS004G004082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082E2.g.hi = N3.frac (-15082804253) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-120662434024 : Int) * 137438953472 = (-15082804253 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E2AtanValue.hi))) = q11EdgeS004G004082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082E2.l.lo = N3.frac (-125167997503) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-125167997503 : Int) * 274877906944 = (-125167997503 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.lo) = q11EdgeS004G004082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082E2.l.hi = N3.frac (-250335995005) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-250335995005 : Int) * 549755813888 = (-250335995005 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E2LogValue.hi) = q11EdgeS004G004082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082E2.a.lo = N3.frac (97596691529) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (97596691529 : Int) * 274877906944 = (97596691529 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G004082E2AtanValue.lo = q11EdgeS004G004082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082E2.a.hi = N3.frac (195193383059) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (195193383059 : Int) * 549755813888 = (195193383059 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G004082E2AtanValue.hi = q11EdgeS004G004082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082E2_exact : edge (q11EdgeS004G004082X - 2) q11EdgeS004G004082Y = q11EdgeS004G004082E2 := by
  rw [q11EdgeS004G004082E2U_exact]
  exact q11EdgeS004G004082E2AtU_exact

end Li2Lean.P0.Q11Data
end
