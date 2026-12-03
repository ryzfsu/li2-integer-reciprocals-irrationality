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
def q11EdgeS004G004082P08U : Rat := ((327059561705656408999 : Rat) / 337007526277920005000)
def q11EdgeS004G004082P08LogArgument : Rat := ((147130431451233665379955996439363968182001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082P08AtanArgument : Rat := ((327059561705656408999 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082P08U_exact : q11EdgeS004G004082X - pinnedEdge 8 = q11EdgeS004G004082P08U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (40 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (327059561705656408999 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 8) = N3.frac (327059561705656408999) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P08U = N3.frac (327059561705656408999) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (327059561705656408999 : Int) * 337007526277920005000 = (327059561705656408999 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 8) = q11EdgeS004G004082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P08LogArgument_exact : q11EdgeS004G004082P08U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P08LogArgument := by
  have hBridge1 : q11EdgeS004G004082P08U = N3.frac (327059561705656408999) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327059561705656408999 : Int) * (327059561705656408999 : Int) * (113574072767962942699154789179200025000000 : Int) = (106967956903096072186049746439363968182001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082P08U * q11EdgeS004G004082P08U) = N3.frac (106967956903096072186049746439363968182001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08U ^ 2) = (q11EdgeS004G004082P08U * q11EdgeS004G004082P08U) := pow_two q11EdgeS004G004082P08U
  have hBridge8 : (q11EdgeS004G004082P08U ^ 2) = N3.frac (106967956903096072186049746439363968182001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((106967956903096072186049746439363968182001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (147130431451233665379955996439363968182001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P08U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P08LogArgument = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147130431451233665379955996439363968182001 : Int) * 113574072767962942699154789179200025000000 = (147130431451233665379955996439363968182001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082P08U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P08AtanArgument_exact : q11EdgeS004G004082P08U / q11EdgeS004G004082Y = q11EdgeS004G004082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P08U = N3.frac (327059561705656408999) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327059561705656408999 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (327059561705656408999 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P08U / q11EdgeS004G004082Y) = N3.frac (327059561705656408999) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P08AtanArgument = N3.frac (327059561705656408999) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327059561705656408999 : Int) * 200405774737500000000 = (327059561705656408999 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P08U / q11EdgeS004G004082Y) = q11EdgeS004G004082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P08LogK : Int := 0
def q11EdgeS004G004082P08LogDown : Rat := ((712185520153 : Rat) / 549755813888)
def q11EdgeS004G004082P08LogUp : Rat := ((1424371040307 : Rat) / 1099511627776)
def q11EdgeS004G004082P08LogY : Rat := ((162429706265 : Rat) / 1261941334041)
theorem q11EdgeS004G004082P08LogK_exact : logRed q11EdgeS004G004082P08LogArgument = q11EdgeS004G004082P08LogK := by
  have hBridge1 : q11EdgeS004G004082P08LogArgument = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (34850025498805335722011246473935705818001 : Int) * 147130431451233665379955996439363968182001 + (-45146741353560867581923498585387114367302 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P08LogArgument.num = (147130431451233665379955996439363968182001 : Int) ∧ q11EdgeS004G004082P08LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (34850025498805335722011246473935705818001) (-45146741353560867581923498585387114367302) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147130431451233665379955996439363968182001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147130431451233665379955996439363968182001 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147130431451233665379955996439363968182001 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147130431451233665379955996439363968182001 : Int) * 1 * (113574072767962942699154789179200025000000 : Int) = (147130431451233665379955996439363968182001 : Int) * 113574072767962942699154789179200025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P08LogArgument / pow2z (0 : Int)) = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (147130431451233665379955996439363968182001 : Int) * 3 ≤ (4 : Int) * 113574072767962942699154789179200025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12904996718150774656751167398708195453997 rfl
  have hBridge42 : (q11EdgeS004G004082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt45 : (2 : Int) * 113574072767962942699154789179200025000000 ≤ (147130431451233665379955996439363968182001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214243148817775110741558410959691854546003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147130431451233665379955996439363968182001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G004082P08LogDown_exact : rdn (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK) = q11EdgeS004G004082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogArgument = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147130431451233665379955996439363968182001 : Int) * 1 * (113574072767962942699154789179200025000000 : Int) = (147130431451233665379955996439363968182001 : Int) * 113574072767962942699154789179200025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK) = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113574072767962942699154789179200025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1424371040306 : Int) * 113574072767962942699154789179200025000000 ≤ (147130431451233665379955996439363968182001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38391744394140518197885271803383284859776 rfl
  have hInt18 : (147130431451233665379955996439363968182001 : Int) * 1099511627776 < ((1424371040306 : Int)+1) * 113574072767962942699154789179200025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75182328373822424501269517375816740140223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK)) = N3.frac (1424371040306) 1099511627776 := root129_rdn_cert (1424371040306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P08LogDown = N3.frac (712185520153) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1424371040306 : Int) * 549755813888 = (712185520153 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK)) = q11EdgeS004G004082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P08LogUp_exact : rup (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK) = q11EdgeS004G004082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogArgument = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147130431451233665379955996439363968182001 : Int) * 1 * (113574072767962942699154789179200025000000 : Int) = (147130431451233665379955996439363968182001 : Int) * 113574072767962942699154789179200025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK) = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113574072767962942699154789179200025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1424371040307 : Int)-1) * 113574072767962942699154789179200025000000 < (147130431451233665379955996439363968182001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38391744394140518197885271803383284859775 rfl
  have hInt18 : (147130431451233665379955996439363968182001 : Int) * 1099511627776 ≤ (1424371040307 : Int) * 113574072767962942699154789179200025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75182328373822424501269517375816740140224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK)) = N3.frac (1424371040307) 1099511627776 := root129_rup_cert (1424371040307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P08LogUp = N3.frac (1424371040307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1424371040307 : Int) * 1099511627776 = (1424371040307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P08LogArgument / pow2z q11EdgeS004G004082P08LogK)) = q11EdgeS004G004082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P08LogY_exact : logCoordinate q11EdgeS004G004082P08LogDown = q11EdgeS004G004082P08LogY := by
  have hBridge1 : q11EdgeS004G004082P08LogDown = N3.frac (712185520153) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((712185520153 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (162429706265 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P08LogDown - (1 : Rat)) = N3.frac (162429706265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((712185520153 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1261941334041 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P08LogDown + (1 : Rat)) = N3.frac (1261941334041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162429706265 : Int) * 549755813888 * (1261941334041 : Int) = (162429706265 : Int) * 549755813888 * (1261941334041 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P08LogDown - (1 : Rat)) / (q11EdgeS004G004082P08LogDown + (1 : Rat))) = N3.frac (162429706265) (1261941334041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P08LogDown = ((q11EdgeS004G004082P08LogDown - (1 : Rat)) / (q11EdgeS004G004082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P08LogDown = N3.frac (162429706265) (1261941334041) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt23 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162429706265 : Int) * 1261941334041 = (162429706265 : Int) * 1261941334041 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P08LogDown = q11EdgeS004G004082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P08LogH0 : Rat := ((264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884 : Rat) / 262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959)
def q11EdgeS004G004082P08LogH1 : Rat := ((55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293 : Rat) / 165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439)
def q11EdgeS004G004082P08LogH2 : Rat := ((104901085576219501966689625165631611107921607052906596671775094286054938144 : Rat) / 518291955877445366810167787946404068877088309491013909365264455875906557595)
def q11EdgeS004G004082P08LogH3 : Rat := ((9420271491431154739494005770721816590423743446557 : Rat) / 65091777747250475667242414496694107964788559565199)
def q11EdgeS004G004082P08LogH4 : Rat := ((657589108202554585982908 : Rat) / 5839151745390988733095497)
def q11EdgeS004G004082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P08LogP1 : Rat := ((26383409477334180250225 : Rat) / 1592495930561178745389681)
def q11EdgeS004G004082P08LogP2 : Rat := ((696084295648687042290736669204290443612550625 : Rat) / 2536043288853914636386068097273796414212541281761)
def q11EdgeS004G004082P08LogP3 : Rat := ((18365077002841057198278092742081324076382175107857291545812980140625 : Rat) / 4038638617226847014105203542439512225016272541488420072976086669162908241)
def q11EdgeS004G004082P08LogP4 : Rat := ((484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625 : Rat) / 6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121)
def q11EdgeS004G004082P08LogP5 : Rat := ((12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625 : Rat) / 10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401)
def q11EdgeS004G004082P08LogP6 : Rat := ((337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625 : Rat) / 16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081)
theorem q11EdgeS004G004082P08LogH6_exact : hsum (q11EdgeS004G004082P08LogY ^ 2) 6 0 = q11EdgeS004G004082P08LogH6 := by
  have hBridge1 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt2 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge6 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge8 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P08LogH5_exact : hsum (q11EdgeS004G004082P08LogY ^ 2) 5 1 = q11EdgeS004G004082P08LogH5 := by
  have hBridge1 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt2 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge6 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge8 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26383409477334180250225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1592495930561178745389681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH6)) = q11EdgeS004G004082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 5 0 q11EdgeS004G004082P08LogH6 q11EdgeS004G004082P08LogH5 q11EdgeS004G004082P08LogH6_exact hBridge32
theorem q11EdgeS004G004082P08LogH4_exact : hsum (q11EdgeS004G004082P08LogY ^ 2) 4 2 = q11EdgeS004G004082P08LogH4 := by
  have hBridge1 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt2 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge6 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge8 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogH4 = N3.frac (657589108202554585982908) (5839151745390988733095497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17517455236172966199286491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26383409477334180250225 : Int) * (1 : Int) * (17517455236172966199286491 : Int) = (26383409477334180250225 : Int) * 1592495930561178745389681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH5) = N3.frac (26383409477334180250225) (17517455236172966199286491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17517455236172966199286491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5839151745390988733095497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17517455236172966199286491 + (26383409477334180250225 : Int) * 9) * (5839151745390988733095497 : Int) = (657589108202554585982908 : Int) * 9 * 17517455236172966199286491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH5)) = N3.frac (657589108202554585982908) (5839151745390988733095497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5839151745390988733095497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5839151745390988733095497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (657589108202554585982908 : Int) * 5839151745390988733095497 = (657589108202554585982908 : Int) * 5839151745390988733095497 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH5)) = q11EdgeS004G004082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 4 1 q11EdgeS004G004082P08LogH5 q11EdgeS004G004082P08LogH4 q11EdgeS004G004082P08LogH5_exact hBridge32
theorem q11EdgeS004G004082P08LogH3_exact : hsum (q11EdgeS004G004082P08LogY ^ 2) 3 3 = q11EdgeS004G004082P08LogH3 := by
  have hBridge1 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt2 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge6 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge8 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogH3 = N3.frac (9420271491431154739494005770721816590423743446557) (65091777747250475667242414496694107964788559565199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P08LogH4 = N3.frac (657589108202554585982908) (5839151745390988733095497) := rfl
  have hInt19 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5839151745390988733095497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9298825392464353666748916356670586852112651366457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26383409477334180250225 : Int) * (657589108202554585982908 : Int) * (9298825392464353666748916356670586852112651366457 : Int) = (17349442709543010392155630578747105473013154300 : Int) * 1592495930561178745389681 * 5839151745390988733095497 := rfl
  have hBridge23 : ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH4) = N3.frac (17349442709543010392155630578747105473013154300) (9298825392464353666748916356670586852112651366457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9298825392464353666748916356670586852112651366457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65091777747250475667242414496694107964788559565199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9298825392464353666748916356670586852112651366457 + (17349442709543010392155630578747105473013154300 : Int) * 7) * (65091777747250475667242414496694107964788559565199 : Int) = (9420271491431154739494005770721816590423743446557 : Int) * 7 * 9298825392464353666748916356670586852112651366457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH4)) = N3.frac (9420271491431154739494005770721816590423743446557) (65091777747250475667242414496694107964788559565199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65091777747250475667242414496694107964788559565199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65091777747250475667242414496694107964788559565199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9420271491431154739494005770721816590423743446557 : Int) * 65091777747250475667242414496694107964788559565199 = (9420271491431154739494005770721816590423743446557 : Int) * 65091777747250475667242414496694107964788559565199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH4)) = q11EdgeS004G004082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 3 2 q11EdgeS004G004082P08LogH4 q11EdgeS004G004082P08LogH3 q11EdgeS004G004082P08LogH4_exact hBridge32
theorem q11EdgeS004G004082P08LogH2_exact : hsum (q11EdgeS004G004082P08LogY ^ 2) 2 4 = q11EdgeS004G004082P08LogH2 := by
  have hBridge1 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt2 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge6 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge8 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogH2 = N3.frac (104901085576219501966689625165631611107921607052906596671775094286054938144) (518291955877445366810167787946404068877088309491013909365264455875906557595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P08LogH3 = N3.frac (9420271491431154739494005770721816590423743446557) (65091777747250475667242414496694107964788559565199) := rfl
  have hInt19 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65091777747250475667242414496694107964788559565199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103658391175489073362033557589280813775417661898202781873052891175181311519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26383409477334180250225 : Int) * (9420271491431154739494005770721816590423743446557 : Int) * (103658391175489073362033557589280813775417661898202781873052891175181311519 : Int) = (248538880146085720931213515270159466500789030940762959744440622174725325 : Int) * 1592495930561178745389681 * 65091777747250475667242414496694107964788559565199 := rfl
  have hBridge23 : ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH3) = N3.frac (248538880146085720931213515270159466500789030940762959744440622174725325) (103658391175489073362033557589280813775417661898202781873052891175181311519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103658391175489073362033557589280813775417661898202781873052891175181311519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (518291955877445366810167787946404068877088309491013909365264455875906557595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103658391175489073362033557589280813775417661898202781873052891175181311519 + (248538880146085720931213515270159466500789030940762959744440622174725325 : Int) * 5) * (518291955877445366810167787946404068877088309491013909365264455875906557595 : Int) = (104901085576219501966689625165631611107921607052906596671775094286054938144 : Int) * 5 * 103658391175489073362033557589280813775417661898202781873052891175181311519 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH3)) = N3.frac (104901085576219501966689625165631611107921607052906596671775094286054938144) (518291955877445366810167787946404068877088309491013909365264455875906557595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (518291955877445366810167787946404068877088309491013909365264455875906557595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (518291955877445366810167787946404068877088309491013909365264455875906557595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104901085576219501966689625165631611107921607052906596671775094286054938144 : Int) * 518291955877445366810167787946404068877088309491013909365264455875906557595 = (104901085576219501966689625165631611107921607052906596671775094286054938144 : Int) * 518291955877445366810167787946404068877088309491013909365264455875906557595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH3)) = q11EdgeS004G004082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 2 3 q11EdgeS004G004082P08LogH3 q11EdgeS004G004082P08LogH2 q11EdgeS004G004082P08LogH3_exact hBridge32
theorem q11EdgeS004G004082P08LogH1_exact : hsum (q11EdgeS004G004082P08LogY ^ 2) 1 5 = q11EdgeS004G004082P08LogH1 := by
  have hBridge1 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt2 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge6 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge8 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogH1 = N3.frac (55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293) (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P08LogH2 = N3.frac (104901085576219501966689625165631611107921607052906596671775094286054938144) (518291955877445366810167787946404068877088309491013909365264455875906557595) := rfl
  have hInt19 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518291955877445366810167787946404068877088309491013909365264455875906557595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26383409477334180250225 : Int) * (104901085576219501966689625165631611107921607052906596671775094286054938144 : Int) * (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) = (553529659074854697009382873277851192349655925232588215030110426457719471434899039529011763416480 : Int) * 1592495930561178745389681 * 518291955877445366810167787946404068877088309491013909365264455875906557595 := rfl
  have hBridge23 : ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH2) = N3.frac (553529659074854697009382873277851192349655925232588215030110426457719471434899039529011763416480) (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 + (553529659074854697009382873277851192349655925232588215030110426457719471434899039529011763416480 : Int) * 3) * (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) = (55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293 : Int) * 3 * 165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH2)) = N3.frac (55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293) (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293 : Int) * 165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 = (55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293 : Int) * 165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH2)) = q11EdgeS004G004082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 1 4 q11EdgeS004G004082P08LogH2 q11EdgeS004G004082P08LogH1 q11EdgeS004G004082P08LogH2_exact hBridge32
theorem q11EdgeS004G004082P08LogH0_exact : hsum (q11EdgeS004G004082P08LogY ^ 2) 0 6 = q11EdgeS004G004082P08LogH0 := by
  have hBridge1 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt2 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge6 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge8 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P08LogH0 = N3.frac (264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884) (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P08LogH1 = N3.frac (55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293) (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439) := rfl
  have hInt19 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26383409477334180250225 : Int) * (55578718364236571696170581362119513744705986560239300413430373981254814350585754006769775866428293 : Int) * (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) = (1466356084829086413568882261138465985292584504831613363273305203424731597616790846082565094900792731720142934131759615925 : Int) * 1592495930561178745389681 * 165075566115485150997483595466524987657068991905020136595200790664391284637452564901722292309035439 := rfl
  have hBridge23 : ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH1) = N3.frac (1466356084829086413568882261138465985292584504831613363273305203424731597616790846082565094900792731720142934131759615925) (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 + (1466356084829086413568882261138465985292584504831613363273305203424731597616790846082565094900792731720142934131759615925 : Int) * 1) * (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) = (264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884 : Int) * 1 * 262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH1)) = N3.frac (264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884) (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884 : Int) * 262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 = (264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884 : Int) * 262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P08LogY ^ 2) * q11EdgeS004G004082P08LogH1)) = q11EdgeS004G004082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 0 5 q11EdgeS004G004082P08LogH1 q11EdgeS004G004082P08LogH0 q11EdgeS004G004082P08LogH1_exact hBridge32
theorem q11EdgeS004G004082P08LogP0_exact : (q11EdgeS004G004082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P08LogP0 := by
  have hBridge1 : q11EdgeS004G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P08LogP1_exact : (q11EdgeS004G004082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P08LogP1 := by
  have hBridge1 : q11EdgeS004G004082P08LogP1 = N3.frac (26383409477334180250225) (1592495930561178745389681) := rfl
  have hBridge2 : q11EdgeS004G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt4 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge8 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge10 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26383409477334180250225 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1 * 1592495930561178745389681 := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogP0 * (q11EdgeS004G004082P08LogY ^ 2)) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26383409477334180250225 : Int) * 1592495930561178745389681 = (26383409477334180250225 : Int) * 1592495930561178745389681 := rfl
  have hBridge19 : (q11EdgeS004G004082P08LogP0 * (q11EdgeS004G004082P08LogY ^ 2)) = q11EdgeS004G004082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 0 q11EdgeS004G004082P08LogP0 q11EdgeS004G004082P08LogP1 q11EdgeS004G004082P08LogP0_exact hBridge19
theorem q11EdgeS004G004082P08LogP2_exact : (q11EdgeS004G004082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P08LogP2 := by
  have hBridge1 : q11EdgeS004G004082P08LogP2 = N3.frac (696084295648687042290736669204290443612550625) (2536043288853914636386068097273796414212541281761) := rfl
  have hBridge2 : q11EdgeS004G004082P08LogP1 = N3.frac (26383409477334180250225) (1592495930561178745389681) := rfl
  have hBridge3 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt4 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge8 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge10 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge9.trans hBridge8
  have hInt11 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2536043288853914636386068097273796414212541281761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26383409477334180250225 : Int) * (26383409477334180250225 : Int) * (2536043288853914636386068097273796414212541281761 : Int) = (696084295648687042290736669204290443612550625 : Int) * 1592495930561178745389681 * 1592495930561178745389681 := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogP1 * (q11EdgeS004G004082P08LogY ^ 2)) = N3.frac (696084295648687042290736669204290443612550625) (2536043288853914636386068097273796414212541281761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2536043288853914636386068097273796414212541281761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2536043288853914636386068097273796414212541281761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (696084295648687042290736669204290443612550625 : Int) * 2536043288853914636386068097273796414212541281761 = (696084295648687042290736669204290443612550625 : Int) * 2536043288853914636386068097273796414212541281761 := rfl
  have hBridge19 : (q11EdgeS004G004082P08LogP1 * (q11EdgeS004G004082P08LogY ^ 2)) = q11EdgeS004G004082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 1 q11EdgeS004G004082P08LogP1 q11EdgeS004G004082P08LogP2 q11EdgeS004G004082P08LogP1_exact hBridge19
theorem q11EdgeS004G004082P08LogP3_exact : (q11EdgeS004G004082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P08LogP3 := by
  have hBridge1 : q11EdgeS004G004082P08LogP3 = N3.frac (18365077002841057198278092742081324076382175107857291545812980140625) (4038638617226847014105203542439512225016272541488420072976086669162908241) := rfl
  have hBridge2 : q11EdgeS004G004082P08LogP2 = N3.frac (696084295648687042290736669204290443612550625) (2536043288853914636386068097273796414212541281761) := rfl
  have hBridge3 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt4 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge8 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge10 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge9.trans hBridge8
  have hInt11 : (2536043288853914636386068097273796414212541281761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4038638617226847014105203542439512225016272541488420072976086669162908241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (696084295648687042290736669204290443612550625 : Int) * (26383409477334180250225 : Int) * (4038638617226847014105203542439512225016272541488420072976086669162908241 : Int) = (18365077002841057198278092742081324076382175107857291545812980140625 : Int) * 2536043288853914636386068097273796414212541281761 * 1592495930561178745389681 := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogP2 * (q11EdgeS004G004082P08LogY ^ 2)) = N3.frac (18365077002841057198278092742081324076382175107857291545812980140625) (4038638617226847014105203542439512225016272541488420072976086669162908241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4038638617226847014105203542439512225016272541488420072976086669162908241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4038638617226847014105203542439512225016272541488420072976086669162908241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18365077002841057198278092742081324076382175107857291545812980140625 : Int) * 4038638617226847014105203542439512225016272541488420072976086669162908241 = (18365077002841057198278092742081324076382175107857291545812980140625 : Int) * 4038638617226847014105203542439512225016272541488420072976086669162908241 := rfl
  have hBridge19 : (q11EdgeS004G004082P08LogP2 * (q11EdgeS004G004082P08LogY ^ 2)) = q11EdgeS004G004082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 2 q11EdgeS004G004082P08LogP2 q11EdgeS004G004082P08LogP3 q11EdgeS004G004082P08LogP2_exact hBridge19
theorem q11EdgeS004G004082P08LogP4_exact : (q11EdgeS004G004082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P08LogP4 := by
  have hBridge1 : q11EdgeS004G004082P08LogP4 = N3.frac (484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625) (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121) := rfl
  have hBridge2 : q11EdgeS004G004082P08LogP3 = N3.frac (18365077002841057198278092742081324076382175107857291545812980140625) (4038638617226847014105203542439512225016272541488420072976086669162908241) := rfl
  have hBridge3 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt4 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge8 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge10 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge9.trans hBridge8
  have hInt11 : (4038638617226847014105203542439512225016272541488420072976086669162908241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18365077002841057198278092742081324076382175107857291545812980140625 : Int) * (26383409477334180250225 : Int) * (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 : Int) = (484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625 : Int) * 4038638617226847014105203542439512225016272541488420072976086669162908241 * 1592495930561178745389681 := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogP3 * (q11EdgeS004G004082P08LogY ^ 2)) = N3.frac (484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625) (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625 : Int) * 6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 = (484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625 : Int) * 6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 := rfl
  have hBridge19 : (q11EdgeS004G004082P08LogP3 * (q11EdgeS004G004082P08LogY ^ 2)) = q11EdgeS004G004082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 3 q11EdgeS004G004082P08LogP3 q11EdgeS004G004082P08LogP4 q11EdgeS004G004082P08LogP3_exact hBridge19
theorem q11EdgeS004G004082P08LogP5_exact : (q11EdgeS004G004082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P08LogP5 := by
  have hBridge1 : q11EdgeS004G004082P08LogP5 = N3.frac (12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625) (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401) := rfl
  have hBridge2 : q11EdgeS004G004082P08LogP4 = N3.frac (484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625) (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121) := rfl
  have hBridge3 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt4 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge8 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge10 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge9.trans hBridge8
  have hInt11 : (6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484533346648728750437960117663337432813214243881660275223627675964148976457572018187890625 : Int) * (26383409477334180250225 : Int) * (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 : Int) = (12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625 : Int) * 6431515562940979908992867355838635882742947736559226101111719116794465635225424606560608791261121 * 1592495930561178745389681 := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogP4 * (q11EdgeS004G004082P08LogY ^ 2)) = N3.frac (12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625) (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625 : Int) * 10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 = (12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625 : Int) * 10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 := rfl
  have hBridge19 : (q11EdgeS004G004082P08LogP4 * (q11EdgeS004G004082P08LogY ^ 2)) = q11EdgeS004G004082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 4 q11EdgeS004G004082P08LogP4 q11EdgeS004G004082P08LogP5 q11EdgeS004G004082P08LogP4_exact hBridge19
theorem q11EdgeS004G004082P08LogP6_exact : (q11EdgeS004G004082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P08LogP6 := by
  have hBridge1 : q11EdgeS004G004082P08LogP6 = N3.frac (337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625) (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081) := rfl
  have hBridge2 : q11EdgeS004G004082P08LogP5 = N3.frac (12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625) (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401) := rfl
  have hBridge3 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hInt4 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge8 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge10 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge9.trans hBridge8
  have hInt11 : (10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12783641690056517779332673707906441010792311998464914033536394126414687482296489996150178933398440665127431640625 : Int) * (26383409477334180250225 : Int) * (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 : Int) = (337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625 : Int) * 10242162361324399169848338693684124888637345157953489807796232907321634595683895783742636534407634653762557444460569892401 * 1592495930561178745389681 := rfl
  have hBridge15 : (q11EdgeS004G004082P08LogP5 * (q11EdgeS004G004082P08LogY ^ 2)) = N3.frac (337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625) (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625 : Int) * 16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 = (337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625 : Int) * 16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 := rfl
  have hBridge19 : (q11EdgeS004G004082P08LogP5 * (q11EdgeS004G004082P08LogY ^ 2)) = q11EdgeS004G004082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08LogY ^ 2) 5 q11EdgeS004G004082P08LogP5 q11EdgeS004G004082P08LogP6 q11EdgeS004G004082P08LogP5_exact hBridge19
def q11EdgeS004G004082P08LogPositive : QI := ⟨((284624235943 : Rat) / 1099511627776), ((284624235957 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P08LogPositive_exact : logPos q11EdgeS004G004082P08LogArgument q11EdgeS004G004082P08LogK = q11EdgeS004G004082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P08LogArgument q11EdgeS004G004082P08LogK q11EdgeS004G004082P08LogDown q11EdgeS004G004082P08LogUp q11EdgeS004G004082P08LogY q11EdgeS004G004082P08LogH0 q11EdgeS004G004082P08LogP6 q11EdgeS004G004082P08LogPositive
    q11EdgeS004G004082P08LogDown_exact q11EdgeS004G004082P08LogUp_exact q11EdgeS004G004082P08LogY_exact q11EdgeS004G004082P08LogH0_exact q11EdgeS004G004082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P08LogDown = N3.frac (712185520153) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G004082P08LogUp = N3.frac (1424371040307) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P08LogY = N3.frac (162429706265) (1261941334041) := rfl
  have hBridge7 : q11EdgeS004G004082P08LogH0 = N3.frac (264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884) (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959) := rfl
  have hBridge8 : q11EdgeS004G004082P08LogP6 = N3.frac (337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625) (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (712185520153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712185520152 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1261941334041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261941334040 rfl
  have hInt15 : (0 : Int) * 1261941334041 ≤ (162429706265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162429706265 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G004082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162429706265 : Int) * (264348523358821998439676242065697671460317776892304518430043283158013352886836782628810236144696748844959117341953053520884 : Int) * (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 : Int) = (42938053000759948402976900320430309607593890104174827467524209434592330490356688387395301183408378952387187455787102044817012163138260 : Int) * 1261941334041 * 262882167273992912026107359804559205475025192387472905066769977954588621289219991782727671049795956113238974407821293904959 := rfl
  have hBridge21 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0) = N3.frac (42938053000759948402976900320430309607593890104174827467524209434592330490356688387395301183408378952387187455787102044817012163138260) (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (42938053000759948402976900320430309607593890104174827467524209434592330490356688387395301183408378952387187455787102044817012163138260 : Int) * (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 : Int) = (85876106001519896805953800640860619215187780208349654935048418869184660980713376774790602366816757904774374911574204089634024326276520 : Int) * 1 * 331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) = N3.frac (85876106001519896805953800640860619215187780208349654935048418869184660980713376774790602366816757904774374911574204089634024326276520) (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20583022696160455366589545106289142592528496898180042245220859387295520156360688555876913757025889190878610703382744107337044846917012971178543629992138331321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162429706265 : Int) * (337276053320281468423634487246817079826705796676915799113547671406866707983223964433213340671222847343986877871032383740300644775390625 : Int) * (20583022696160455366589545106289142592528496898180042245220859387295520156360688555876913757025889190878610703382744107337044846917012971178543629992138331321 : Int) = (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625 : Int) * 1261941334041 * 16310601880555978911684297022091271332128942511968433234813238651447625355024099651466781792025643513318471997476141593314767389647217552985714081 := rfl
  have hBridge31 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) = N3.frac (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625) (20583022696160455366589545106289142592528496898180042245220859387295520156360688555876913757025889190878610703382744107337044846917012971178543629992138331321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1261941334041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (162429706265 : Int) * (162429706265 : Int) * (1592495930561178745389681 : Int) = (26383409477334180250225 : Int) * 1261941334041 * 1261941334041 := rfl
  have hBridge36 : (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) = N3.frac (26383409477334180250225) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G004082P08LogY ^ 2) = (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogY) := pow_two q11EdgeS004G004082P08LogY
  have hBridge38 : (q11EdgeS004G004082P08LogY ^ 2) = N3.frac (26383409477334180250225) (1592495930561178745389681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1592495930561178745389681 - (26383409477334180250225 : Int) * 1) * (1592495930561178745389681 : Int) = (1566112521083844565139456 : Int) * 1 * 1592495930561178745389681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2)) = N3.frac (1566112521083844565139456) (1592495930561178745389681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (20583022696160455366589545106289142592528496898180042245220859387295520156360688555876913757025889190878610703382744107337044846917012971178543629992138331321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1592495930561178745389681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20242016916709138907762938349094468334451509941128947743878744902374186738057110697829608997306438226785419930895971954730204022015948325802057083030230532096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1566112521083844565139456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625 : Int) * 1592495930561178745389681 * (20242016916709138907762938349094468334451509941128947743878744902374186738057110697829608997306438226785419930895971954730204022015948325802057083030230532096 : Int) = (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625 : Int) * 20583022696160455366589545106289142592528496898180042245220859387295520156360688555876913757025889190878610703382744107337044846917012971178543629992138331321 * (1566112521083844565139456 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))) = N3.frac (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625) (20242016916709138907762938349094468334451509941128947743878744902374186738057110697829608997306438226785419930895971954730204022015948325802057083030230532096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (20242016916709138907762938349094468334451509941128947743878744902374186738057110697829608997306438226785419930895971954730204022015948325802057083030230532096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625 : Int) * (10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 : Int) = (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625 : Int) * 1 * 20242016916709138907762938349094468334451509941128947743878744902374186738057110697829608997306438226785419930895971954730204022015948325802057083030230532096 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2)))) = N3.frac (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625) (10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G004082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G004082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G004082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G004082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1424371040307 : Int) * 549755813888 - (712185520153 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G004082P08LogUp - q11EdgeS004G004082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1424371040306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (712185520153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1424371040306 : Int) = (1 : Int) * 1099511627776 * (712185520153 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G004082P08LogUp - q11EdgeS004G004082P08LogDown) / q11EdgeS004G004082P08LogDown) = N3.frac (1) (1424371040306) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((85876106001519896805953800640860619215187780208349654935048418869184660980713376774790602366816757904774374911574204089634024326276520 : Int) * 10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 - (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625 : Int) * 331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319) * (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) = (201737467302137359202129678424412142463043045738490814283376098722997759288573784879924702970364752680079120873303382538073300624148523622428919007145900606555 : Int) * 331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 * 10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) = N3.frac (201737467302137359202129678424412142463043045738490814283376098722997759288573784879924702970364752680079120873303382538073300624148523622428919007145900606555) (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G004082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((201737467302137359202129678424412142463043045738490814283376098722997759288573784879924702970364752680079120873303382538073300624148523622428919007145900606555 : Int) * 1 + (0 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) * (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) = (201737467302137359202129678424412142463043045738490814283376098722997759288573784879924702970364752680079120873303382538073300624148523622428919007145900606555 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) + ((q11EdgeS004G004082P08LogK : Rat) * L2.lo)) = N3.frac (201737467302137359202129678424412142463043045738490814283376098722997759288573784879924702970364752680079120873303382538073300624148523622428919007145900606555) (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((85876106001519896805953800640860619215187780208349654935048418869184660980713376774790602366816757904774374911574204089634024326276520 : Int) * 10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 + (54783650271031796883173822347224386832436879656804246356151295648692098681722599090595650135306105032440723986606218643239795773656806119384765625 : Int) * 331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319) * (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) = (201737467310574041343868575144420911104515601310686093750523952661845058818472368076909983230316482800916261048299254032010658295207452171572067149531154512805 : Int) * 331741872865331927767004273852053824791120322389530235596701454158901725267077209722622415026384523798387880625640661614750702725409319 * 10121008458354569453881469174547234167225754970564473871939372451187093369028555348914804498653219113392709965447985977365102011007974162901028541515115266048 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) = N3.frac (201737467310574041343868575144420911104515601310686093750523952661845058818472368076909983230316482800916261048299254032010658295207452171572067149531154512805) (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1424371040306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((201737467310574041343868575144420911104515601310686093750523952661845058818472368076909983230316482800916261048299254032010658295207452171572067149531154512805 : Int) * 1424371040306 + (1 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) * (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) = (201737467311121172413822005074127375487524932172731370863815732092766405810250208498273211447122471858411887482923744135617651700909784390221149169365508979621 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 * 1424371040306 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) + ((q11EdgeS004G004082P08LogUp - q11EdgeS004G004082P08LogDown) / q11EdgeS004G004082P08LogDown)) = N3.frac (201737467311121172413822005074127375487524932172731370863815732092766405810250208498273211447122471858411887482923744135617651700909784390221149169365508979621) (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G004082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((201737467311121172413822005074127375487524932172731370863815732092766405810250208498273211447122471858411887482923744135617651700909784390221149169365508979621 : Int) * 1 + (0 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) * (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Int) = (201737467311121172413822005074127375487524932172731370863815732092766405810250208498273211447122471858411887482923744135617651700909784390221149169365508979621 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) + ((q11EdgeS004G004082P08LogUp - q11EdgeS004G004082P08LogDown) / q11EdgeS004G004082P08LogDown)) + ((q11EdgeS004G004082P08LogK : Rat) * L2.hi)) = N3.frac (201737467311121172413822005074127375487524932172731370863815732092766405810250208498273211447122471858411887482923744135617651700909784390221149169365508979621) (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (284624235943 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 ≤ (201737467302137359202129678424412142463043045738490814283376098722997759288573784879924702970364752680079120873303382538073300624148523622428919007145900606555 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 531278754157639989395187794028920304689772226357700455307468702068304343092192510718893482388628423395570531013329641936938534592758358669753911633281760100352 rfl
  have hInt114 : (201737467302137359202129678424412142463043045738490814283376098722997759288573784879924702970364752680079120873303382538073300624148523622428919007145900606555 : Int) * 1099511627776 < ((284624235943 : Int)+1) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248038897135661858553685332411216726186610906375764032831862976673101846323006251147546464007669448335668136326165278320174320254855651873625286063382115385343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) + ((q11EdgeS004G004082P08LogK : Rat) * L2.lo))) = N3.frac (284624235943) 1099511627776 := root129_rdn_cert (284624235943 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((284624235957 : Int)-1) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 < (201737467311121172413822005074127375487524932172731370863815732092766405810250208498273211447122471858411887482923744135617651700909784390221149169365508979621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277956375368080516376937579918369515635798248938071677595129524006828881667108942596788255778509535630652377109604935357863574507018761033150481031688114667519 rfl
  have hInt118 : (201737467311121172413822005074127375487524932172731370863815732092766405810250208498273211447122471858411887482923744135617651700909784390221149169365508979621 : Int) * 1099511627776 ≤ (284624235957 : Int) * 779317651293301847948873126440137030876383132733464488139331678741406189415198761866439946396297871731238667339494920257112854847614010543379197696663875485696 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501361275925221331571935546521767515240584883795392810544202154734577307748089819269651690617788336100586290229889984899249280340595249510228716664975760818176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) + ((q11EdgeS004G004082P08LogUp - q11EdgeS004G004082P08LogDown) / q11EdgeS004G004082P08LogDown)) + ((q11EdgeS004G004082P08LogK : Rat) * L2.hi))) = N3.frac (284624235957) 1099511627776 := root129_rup_cert (284624235957 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G004082P08LogPositive.lo = N3.frac (284624235943) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G004082P08LogPositive.hi = N3.frac (284624235957) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (284624235943 : Int) * 1099511627776 = (284624235943 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) + ((q11EdgeS004G004082P08LogK : Rat) * L2.lo))) = q11EdgeS004G004082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (284624235957 : Int) * 1099511627776 = (284624235957 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P08LogY * q11EdgeS004G004082P08LogP6) / ((1 : Rat) - (q11EdgeS004G004082P08LogY ^ 2))))) + ((q11EdgeS004G004082P08LogUp - q11EdgeS004G004082P08LogDown) / q11EdgeS004G004082P08LogDown)) + ((q11EdgeS004G004082P08LogK : Rat) * L2.hi))) = q11EdgeS004G004082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G004082P08LogValue : QI := ⟨((284624235943 : Rat) / 1099511627776), ((284624235957 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P08LogValue_exact : logI q11EdgeS004G004082P08LogArgument = q11EdgeS004G004082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P08LogArgument q11EdgeS004G004082P08LogK q11EdgeS004G004082P08LogPositive q11EdgeS004G004082P08LogValue q11EdgeS004G004082P08LogK_exact q11EdgeS004G004082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P08LogArgument = N3.frac (147130431451233665379955996439363968182001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (147130431451233665379955996439363968182001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147130431451233665379955996439363968182000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P08LogPositive.lo = N3.frac (284624235943) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G004082P08LogPositive.hi = N3.frac (284624235957) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082P08LogValue.lo = N3.frac (284624235943) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G004082P08LogValue.hi = N3.frac (284624235957) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (284624235943 : Int) * 1099511627776 = (284624235943 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G004082P08LogPositive.lo = q11EdgeS004G004082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (284624235957 : Int) * 1099511627776 = (284624235957 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082P08LogPositive.hi = q11EdgeS004G004082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P08AtanMagnitude : Rat := ((327059561705656408999 : Rat) / 200405774737500000000)
def q11EdgeS004G004082P08AtanReduced : Rat := ((200405774737500000000 : Rat) / 327059561705656408999)
def q11EdgeS004G004082P08AtanRatio : Rat := ((73751987769343591001 : Rat) / 854524898148812817998)
def q11EdgeS004G004082P08AtanDown : Rat := ((94896202907 : Rat) / 1099511627776)
def q11EdgeS004G004082P08AtanUp : Rat := ((23724050727 : Rat) / 274877906944)
def q11EdgeS004G004082P08AtanIndex : Nat := 2
theorem q11EdgeS004G004082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P08AtanArgument = q11EdgeS004G004082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P08AtanArgument = N3.frac (327059561705656408999) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (327059561705656408999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327059561705656408999 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P08AtanMagnitude = N3.frac (327059561705656408999) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (327059561705656408999 : Int) * 200405774737500000000 = (327059561705656408999 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082P08AtanArgument = q11EdgeS004G004082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P08AtanMagnitude = q11EdgeS004G004082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P08AtanMagnitude = N3.frac (327059561705656408999) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (1 : Int) * 200405774737500000000 < (327059561705656408999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126653786968156408998 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200405774737500000000 * (327059561705656408999 : Int) = (200405774737500000000 : Int) * 1 * (327059561705656408999 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P08AtanMagnitude) = N3.frac (200405774737500000000) (327059561705656408999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P08AtanReduced = N3.frac (200405774737500000000) (327059561705656408999) := rfl
  have hInt14 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200405774737500000000 : Int) * 327059561705656408999 = (200405774737500000000 : Int) * 327059561705656408999 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P08AtanMagnitude) = q11EdgeS004G004082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P08AtanIndex_exact : atIdx q11EdgeS004G004082P08AtanReduced = q11EdgeS004G004082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P08AtanReduced = N3.frac (200405774737500000000) (327059561705656408999) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (327059561705656408999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327059561705656408998 rfl
  have hInt12 : (1 : Int) * 327059561705656408999 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1276186636194343591001 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (327059561705656408999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327059561705656408998 rfl
  have hInt24 : (3 : Int) * 327059561705656408999 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622067512783030773003 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (327059561705656408999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327059561705656408998 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (200405774737500000000 : Int) * 8 < (5 : Int) * 327059561705656408999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32051610628282044994 rfl
  have hBridge37 : q11EdgeS004G004082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G004082P08AtanIndex]
theorem q11EdgeS004G004082P08AtanRatio_exact : (q11EdgeS004G004082P08AtanReduced - (q11EdgeS004G004082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P08AtanReduced * ((q11EdgeS004G004082P08AtanIndex : Rat) / 4)) = q11EdgeS004G004082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P08AtanReduced = N3.frac (200405774737500000000) (327059561705656408999) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G004082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G004082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (654119123411312817998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200405774737500000000 : Int) * 2 - (1 : Int) * 327059561705656408999) * (654119123411312817998 : Int) = (73751987769343591001 : Int) * 327059561705656408999 * 2 := rfl
  have hBridge16 : (q11EdgeS004G004082P08AtanReduced - ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (73751987769343591001) (654119123411312817998) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200405774737500000000 : Int) * (1 : Int) * (327059561705656408999 : Int) = (100202887368750000000 : Int) * 327059561705656408999 * 2 := rfl
  have hBridge22 : (q11EdgeS004G004082P08AtanReduced * ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (100202887368750000000) (327059561705656408999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 327059561705656408999 + (100202887368750000000 : Int) * 1) * (327059561705656408999 : Int) = (427262449074406408999 : Int) * 1 * 327059561705656408999 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P08AtanReduced * ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (427262449074406408999) (327059561705656408999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (654119123411312817998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (327059561705656408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (854524898148812817998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (427262449074406408999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73751987769343591001 : Int) * 327059561705656408999 * (854524898148812817998 : Int) = (73751987769343591001 : Int) * 654119123411312817998 * (427262449074406408999 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P08AtanReduced - ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P08AtanReduced * ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73751987769343591001) (854524898148812817998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P08AtanRatio = N3.frac (73751987769343591001) (854524898148812817998) := rfl
  have hInt35 : (854524898148812817998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (854524898148812817998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73751987769343591001 : Int) * 854524898148812817998 = (73751987769343591001 : Int) * 854524898148812817998 := rfl
  have hBridge38 : ((q11EdgeS004G004082P08AtanReduced - ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P08AtanReduced * ((q11EdgeS004G004082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P08AtanDown_exact : rdn q11EdgeS004G004082P08AtanRatio = q11EdgeS004G004082P08AtanDown := by
  have hBridge1 : q11EdgeS004G004082P08AtanRatio = N3.frac (73751987769343591001) (854524898148812817998) := rfl
  have hInt2 : 0 < (854524898148812817998 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94896202907 : Int) * 854524898148812817998 ≤ (73751987769343591001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173365114642025723590 rfl
  have hInt4 : (73751987769343591001 : Int) * 1099511627776 < ((94896202907 : Int)+1) * 854524898148812817998 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681159783506787094407 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P08AtanRatio) = N3.frac (94896202907) 1099511627776 := root129_rdn_cert (94896202907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94896202907 : Int) * 1099511627776 = (94896202907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P08AtanRatio) = q11EdgeS004G004082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P08AtanUp_exact : rup q11EdgeS004G004082P08AtanRatio = q11EdgeS004G004082P08AtanUp := by
  have hBridge1 : q11EdgeS004G004082P08AtanRatio = N3.frac (73751987769343591001) (854524898148812817998) := rfl
  have hInt2 : 0 < (854524898148812817998 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94896202908 : Int)-1) * 854524898148812817998 < (73751987769343591001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173365114642025723589 rfl
  have hInt4 : (73751987769343591001 : Int) * 1099511627776 ≤ (94896202908 : Int) * 854524898148812817998 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681159783506787094408 rfl
  have hBridge5 : (rup q11EdgeS004G004082P08AtanRatio) = N3.frac (94896202908) 1099511627776 := root129_rup_cert (94896202908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P08AtanUp = N3.frac (23724050727) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94896202908 : Int) * 274877906944 = (23724050727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P08AtanRatio) = q11EdgeS004G004082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P08AtanH0 : Rat := ((811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G004082P08AtanH1 : Rat := ((223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G004082P08AtanH2 : Rat := ((110722519473389852130147622496326558101196887217719413455766188478916969383 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G004082P08AtanH3 : Rat := ((13077772103054191000942576669691534776737285641549 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G004082P08AtanH4 : Rat := ((1201557855620492934955645 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G004082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P08AtanP1 : Rat := ((9005289326166515250649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082P08AtanP2 : Rat := ((81095235847968570294599035873846699294921201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082P08AtanP3 : Rat := ((730286061784667518381097629744722097950372943253295661357219109449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082P08AtanP4 : Rat := ((6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082P08AtanP5 : Rat := ((59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082P08AtanP6 : Rat := ((533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082P08AtanH6_exact : hsum (-q11EdgeS004G004082P08AtanDown ^ 2) 6 0 = q11EdgeS004G004082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge8 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (-9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P08AtanH5_exact : hsum (-q11EdgeS004G004082P08AtanDown ^ 2) 5 1 = q11EdgeS004G004082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge8 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (-9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9005289326166515250649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH6)) = q11EdgeS004G004082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P08AtanDown ^ 2) 5 0 q11EdgeS004G004082P08AtanH6 q11EdgeS004G004082P08AtanH5 q11EdgeS004G004082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1e2ec3c38d61e03 : q11EdgeS004G004082P08AtanH4 = N3.frac (1201557855620492934955645) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanH4_exact : hsum (-q11EdgeS004G004082P08AtanDown ^ 2) 4 2 = q11EdgeS004G004082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge8 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (-9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P08AtanH4 = N3.frac (1201557855620492934955645) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1e2ec3c38d61e03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9005289326166515250649 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-818662666015137750059 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH5) = N3.frac (-818662666015137750059) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-818662666015137750059 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1201557855620492934955645 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH5)) = N3.frac (1201557855620492934955645) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1201557855620492934955645 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1201557855620492934955645 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH5)) = q11EdgeS004G004082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P08AtanDown ^ 2) 4 1 q11EdgeS004G004082P08AtanH5 q11EdgeS004G004082P08AtanH4 q11EdgeS004G004082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8125380b9024fbde : q11EdgeS004G004082P08AtanH3 = N3.frac (13077772103054191000942576669691534776737285641549) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanH3_exact : hsum (-q11EdgeS004G004082P08AtanDown ^ 2) 3 3 = q11EdgeS004G004082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge8 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (-9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P08AtanH3 = N3.frac (13077772103054191000942576669691534776737285641549) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8125380b9024fbde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P08AtanH4 = N3.frac (1201557855620492934955645) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1e2ec3c38d61e03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-9005289326166515250649 : Int) * (1201557855620492934955645 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-10820376131990751841512403536430342880872463605 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH4) = N3.frac (-10820376131990751841512403536430342880872463605) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-10820376131990751841512403536430342880872463605 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13077772103054191000942576669691534776737285641549 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH4)) = N3.frac (13077772103054191000942576669691534776737285641549) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13077772103054191000942576669691534776737285641549 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13077772103054191000942576669691534776737285641549 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH4)) = q11EdgeS004G004082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P08AtanDown ^ 2) 3 2 q11EdgeS004G004082P08AtanH4 q11EdgeS004G004082P08AtanH3 q11EdgeS004G004082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba3212bf00a1f5be : q11EdgeS004G004082P08AtanH2 = N3.frac (110722519473389852130147622496326558101196887217719413455766188478916969383) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanH2_exact : hsum (-q11EdgeS004G004082P08AtanDown ^ 2) 2 4 = q11EdgeS004G004082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge8 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (-9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P08AtanH2 = N3.frac (110722519473389852130147622496326558101196887217719413455766188478916969383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba3212bf00a1f5be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P08AtanH3 = N3.frac (13077772103054191000942576669691534776737285641549) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8125380b9024fbde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-9005289326166515250649 : Int) * (13077772103054191000942576669691534776737285641549 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-117769121529672126720024010095461679186919657088916181179000440503615301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH3) = N3.frac (-117769121529672126720024010095461679186919657088916181179000440503615301) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-117769121529672126720024010095461679186919657088916181179000440503615301 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110722519473389852130147622496326558101196887217719413455766188478916969383 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH3)) = N3.frac (110722519473389852130147622496326558101196887217719413455766188478916969383) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110722519473389852130147622496326558101196887217719413455766188478916969383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110722519473389852130147622496326558101196887217719413455766188478916969383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH3)) = q11EdgeS004G004082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P08AtanDown ^ 2) 2 3 q11EdgeS004G004082P08AtanH3 q11EdgeS004G004082P08AtanH2 q11EdgeS004G004082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ece7c3099464cbc : q11EdgeS004G004082P08AtanH1 = N3.frac (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanH1_exact : hsum (-q11EdgeS004G004082P08AtanDown ^ 2) 1 5 = q11EdgeS004G004082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge8 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (-9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P08AtanH1 = N3.frac (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ece7c3099464cbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P08AtanH2 = N3.frac (110722519473389852130147622496326558101196887217719413455766188478916969383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba3212bf00a1f5be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-9005289326166515250649 : Int) * (110722519473389852130147622496326558101196887217719413455766188478916969383 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-997088322779981764506937042383591605808374404190130733238149162626635330573904941066869703879567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH2) = N3.frac (-997088322779981764506937042383591605808374404190130733238149162626635330573904941066869703879567) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-997088322779981764506937042383591605808374404190130733238149162626635330573904941066869703879567 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH2)) = N3.frac (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH2)) = q11EdgeS004G004082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P08AtanDown ^ 2) 1 4 q11EdgeS004G004082P08AtanH2 q11EdgeS004G004082P08AtanH1 q11EdgeS004G004082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_087a771629d76ceb : q11EdgeS004G004082P08AtanH0 = N3.frac (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanH0_exact : hsum (-q11EdgeS004G004082P08AtanDown ^ 2) 0 6 = q11EdgeS004G004082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge8 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (-9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P08AtanH0 = N3.frac (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_087a771629d76ceb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P08AtanH1 = N3.frac (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ece7c3099464cbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-9005289326166515250649 : Int) * (223281550448915576886970342105419380427475600443258410111201219658706435876393352811344149424460913 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2010714962987529736153664845996075810974992528310259213608271766092674337019132523854416645650145362995128456019898382537 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH1) = N3.frac (-2010714962987529736153664845996075810974992528310259213608271766092674337019132523854416645650145362995128456019898382537) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2010714962987529736153664845996075810974992528310259213608271766092674337019132523854416645650145362995128456019898382537 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH1)) = N3.frac (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P08AtanDown ^ 2)) * q11EdgeS004G004082P08AtanH1)) = q11EdgeS004G004082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P08AtanDown ^ 2) 0 5 q11EdgeS004G004082P08AtanH1 q11EdgeS004G004082P08AtanH0 q11EdgeS004G004082P08AtanH1_exact hBridge33
theorem q11EdgeS004G004082P08AtanP0_exact : (q11EdgeS004G004082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c258beb421b1232 : q11EdgeS004G004082P08AtanP1 = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanP1_exact : (q11EdgeS004G004082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P08AtanP1 = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c258beb421b1232
  have hBridge2 : q11EdgeS004G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge10 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9005289326166515250649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08AtanP0 * (q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9005289326166515250649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9005289326166515250649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P08AtanP0 * (q11EdgeS004G004082P08AtanDown ^ 2)) = q11EdgeS004G004082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08AtanDown ^ 2) 0 q11EdgeS004G004082P08AtanP0 q11EdgeS004G004082P08AtanP1 q11EdgeS004G004082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_931e40a6c6792d99 : q11EdgeS004G004082P08AtanP2 = N3.frac (81095235847968570294599035873846699294921201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanP2_exact : (q11EdgeS004G004082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P08AtanP2 = N3.frac (81095235847968570294599035873846699294921201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_931e40a6c6792d99
  have hBridge2 : q11EdgeS004G004082P08AtanP1 = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c258beb421b1232
  have hBridge3 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge10 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9005289326166515250649 : Int) * (9005289326166515250649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (81095235847968570294599035873846699294921201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08AtanP1 * (q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (81095235847968570294599035873846699294921201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81095235847968570294599035873846699294921201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (81095235847968570294599035873846699294921201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P08AtanP1 * (q11EdgeS004G004082P08AtanDown ^ 2)) = q11EdgeS004G004082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08AtanDown ^ 2) 1 q11EdgeS004G004082P08AtanP1 q11EdgeS004G004082P08AtanP2 q11EdgeS004G004082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7cf2591a0ee3e6d1 : q11EdgeS004G004082P08AtanP3 = N3.frac (730286061784667518381097629744722097950372943253295661357219109449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanP3_exact : (q11EdgeS004G004082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P08AtanP3 = N3.frac (730286061784667518381097629744722097950372943253295661357219109449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7cf2591a0ee3e6d1
  have hBridge2 : q11EdgeS004G004082P08AtanP2 = N3.frac (81095235847968570294599035873846699294921201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_931e40a6c6792d99
  have hBridge3 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge10 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81095235847968570294599035873846699294921201 : Int) * (9005289326166515250649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (730286061784667518381097629744722097950372943253295661357219109449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08AtanP2 * (q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (730286061784667518381097629744722097950372943253295661357219109449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (730286061784667518381097629744722097950372943253295661357219109449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (730286061784667518381097629744722097950372943253295661357219109449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P08AtanP2 * (q11EdgeS004G004082P08AtanDown ^ 2)) = q11EdgeS004G004082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08AtanDown ^ 2) 2 q11EdgeS004G004082P08AtanP2 q11EdgeS004G004082P08AtanP3 q11EdgeS004G004082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_487416ef19bafe8c : q11EdgeS004G004082P08AtanP4 = N3.frac (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanP4_exact : (q11EdgeS004G004082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P08AtanP4 = N3.frac (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_487416ef19bafe8c
  have hBridge2 : q11EdgeS004G004082P08AtanP3 = N3.frac (730286061784667518381097629744722097950372943253295661357219109449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7cf2591a0ee3e6d1
  have hBridge3 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge10 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (730286061784667518381097629744722097950372943253295661357219109449 : Int) * (9005289326166515250649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08AtanP3 * (q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P08AtanP3 * (q11EdgeS004G004082P08AtanDown ^ 2)) = q11EdgeS004G004082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08AtanDown ^ 2) 3 q11EdgeS004G004082P08AtanP3 q11EdgeS004G004082P08AtanP4 q11EdgeS004G004082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fb2ccd2c29705df : q11EdgeS004G004082P08AtanP5 = N3.frac (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanP5_exact : (q11EdgeS004G004082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P08AtanP5 = N3.frac (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fb2ccd2c29705df
  have hBridge2 : q11EdgeS004G004082P08AtanP4 = N3.frac (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_487416ef19bafe8c
  have hBridge3 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge10 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6576437277237646680359752297392403300029502141623162613351126299910507004909512799282401 : Int) * (9005289326166515250649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08AtanP4 * (q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P08AtanP4 * (q11EdgeS004G004082P08AtanDown ^ 2)) = q11EdgeS004G004082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08AtanDown ^ 2) 4 q11EdgeS004G004082P08AtanP4 q11EdgeS004G004082P08AtanP5 q11EdgeS004G004082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f88f4a48509da299 : q11EdgeS004G004082P08AtanP6 = N3.frac (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanP6_exact : (q11EdgeS004G004082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P08AtanP6 = N3.frac (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f88f4a48509da299
  have hBridge2 : q11EdgeS004G004082P08AtanP5 = N3.frac (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fb2ccd2c29705df
  have hBridge3 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94896202907 : Int) * (94896202907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9005289326166515250649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P08AtanDown ^ 2) = (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanDown) := pow_two q11EdgeS004G004082P08AtanDown
  have hBridge10 : (q11EdgeS004G004082P08AtanDown ^ 2) = N3.frac (9005289326166515250649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59222720416911759517599665043030794010534700745666113894580225976928212156235919227429363982288708629849528249 : Int) * (9005289326166515250649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P08AtanP5 * (q11EdgeS004G004082P08AtanDown ^ 2)) = N3.frac (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P08AtanP5 * (q11EdgeS004G004082P08AtanDown ^ 2)) = q11EdgeS004G004082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P08AtanDown ^ 2) 5 q11EdgeS004G004082P08AtanP5 q11EdgeS004G004082P08AtanP6 q11EdgeS004G004082P08AtanP5_exact hBridge19
def q11EdgeS004G004082P08AtanSeries : QI := ⟨((1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343 : Rat) / (4095 * 2 ^ 520)), ((1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G004082P08AtanShifted : QI := ⟨((736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383 : Rat) / (390529632568359375 * 2 ^ 520)), ((147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G004082P08AtanPositive : QI := ⟨((273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491 : Rat) / (78105926513671875 * 2 ^ 520)), ((1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G004082P08AtanValue : QI := ⟨((1122661265737 : Rat) / 1099511627776), ((1122661265739 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bc7ab50a448e3e94 : q11EdgeS004G004082P08AtanSeries.lo = N3.frac (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34b382e913e08d8d : q11EdgeS004G004082P08AtanSeries.hi = N3.frac (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanSeries_exact : atser q11EdgeS004G004082P08AtanRatio = q11EdgeS004G004082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P08AtanRatio q11EdgeS004G004082P08AtanDown q11EdgeS004G004082P08AtanUp q11EdgeS004G004082P08AtanH0 q11EdgeS004G004082P08AtanP6 q11EdgeS004G004082P08AtanSeries
    q11EdgeS004G004082P08AtanDown_exact q11EdgeS004G004082P08AtanUp_exact q11EdgeS004G004082P08AtanH0_exact q11EdgeS004G004082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P08AtanDown = N3.frac (94896202907) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P08AtanUp = N3.frac (23724050727) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082P08AtanH0 = N3.frac (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_087a771629d76ceb
  have hBridge7 : q11EdgeS004G004082P08AtanP6 = N3.frac (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f88f4a48509da299
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94896202907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94896202907 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (94896202907 : Int) * (811397996634388676005460874334952664602882332212895147328049425544211326598285843784483869637593271539314370715395562030903 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (76998588926950250892117297370939296742395438374720280222758237178968266948158579510158086071397587651132724751069196003251876092435021 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanH0) = N3.frac (76998588926950250892117297370939296742395438374720280222758237178968266948158579510158086071397587651132724751069196003251876092435021) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94896202907 : Int) * (533317732036959224002056884167769259543851588212840969855940398396321359090002029894842890727205679854161498841037093733536641083601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (50609827713280336944184454665340827483230486579339966178371990605515729094582841503942890831335338980563391762366301385251271282988632846228107 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanP6) = N3.frac (50609827713280336944184454665340827483230486579339966178371990605515729094582841503942890831335338980563391762366301385251271282988632846228107) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (50609827713280336944184454665340827483230486579339966178371990605515729094582841503942890831335338980563391762366301385251271282988632846228107 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (50609827713280336944184454665340827483230486579339966178371990605515729094582841503942890831335338980563391762366301385251271282988632846228107 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanP6) / (13 : Rat)) = N3.frac (50609827713280336944184454665340827483230486579339966178371990605515729094582841503942890831335338980563391762366301385251271282988632846228107) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((76998588926950250892117297370939296742395438374720280222758237178968266948158579510158086071397587651132724751069196003251876092435021 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (50609827713280336944184454665340827483230486579339966178371990605515729094582841503942890831335338980563391762366301385251271282988632846228107 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanH0) - ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanP6) / (13 : Rat))) = N3.frac (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((76998588926950250892117297370939296742395438374720280222758237178968266948158579510158086071397587651132724751069196003251876092435021 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (50609827713280336944184454665340827483230486579339966178371990605515729094582841503942890831335338980563391762366301385251271282988632846228107 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1210112568959898093266088629620025681166477277966770647755710950509787888248807274845686017432872503889062984618947968477330699645012163372316787364949177919753 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanH0) + ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanP6) / (13 : Rat))) = N3.frac (1210112568959898093266088629620025681166477277966770647755710950509787888248807274845686017432872503889062984618947968477330699645012163372316787364949177919753) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23724050727 : Int) * 1099511627776 - (94896202907 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G004082P08AtanUp - q11EdgeS004G004082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1210112568959898093266088629620025681166477277966770647755710950509787888248807274845686017432872503889062984618947968477330699645012163372316787364949177919753 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanH0) + ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P08AtanUp - q11EdgeS004G004082P08AtanDown)) = N3.frac (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082P08AtanSeries.lo = N3.frac (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc7ab50a448e3e94
  have hBridge52 : q11EdgeS004G004082P08AtanSeries.hi = N3.frac (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34b382e913e08d8d
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanH0) - ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanP6) / (13 : Rat))) = q11EdgeS004G004082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanH0) + ((q11EdgeS004G004082P08AtanDown * q11EdgeS004G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P08AtanUp - q11EdgeS004G004082P08AtanDown)) = q11EdgeS004G004082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4261476b8c1cecdb : q11EdgeS004G004082P08AtanShifted.lo = N3.frac (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef4d1f4374b5f22d : q11EdgeS004G004082P08AtanShifted.hi = N3.frac (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanShifted_exact : atanS q11EdgeS004G004082P08AtanReduced = q11EdgeS004G004082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P08AtanReduced q11EdgeS004G004082P08AtanRatio q11EdgeS004G004082P08AtanIndex q11EdgeS004G004082P08AtanSeries q11EdgeS004G004082P08AtanShifted
    q11EdgeS004G004082P08AtanIndex_exact q11EdgeS004G004082P08AtanRatio_exact q11EdgeS004G004082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P08AtanSeries.lo = N3.frac (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc7ab50a448e3e94
  have hBridge9 : q11EdgeS004G004082P08AtanSeries.hi = N3.frac (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34b382e913e08d8d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1210112568959866209074629263007750844960038113245456212549165966331095513894725799936356430242725019867839243355390213540520408875139455071408504526256054212343 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G004082P08AtanSeries.lo) = N3.frac (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1210112568972681653579632617807533321822480293988811157149924007372556135998473172116152957647265157381107984240847459760272859765769022832723472893278436190473 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G004082P08AtanSeries.hi) = N3.frac (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P08AtanShifted.lo = N3.frac (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4261476b8c1cecdb
  have hBridge21 : q11EdgeS004G004082P08AtanShifted.hi = N3.frac (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef4d1f4374b5f22d
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G004082P08AtanSeries.lo) = q11EdgeS004G004082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G004082P08AtanSeries.hi) = q11EdgeS004G004082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ae3a52a24f4f59dd : q11EdgeS004G004082P08AtanPositive.lo = N3.frac (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9421ee5c9acfc265 : q11EdgeS004G004082P08AtanPositive.hi = N3.frac (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P08AtanPositive_exact : atanP q11EdgeS004G004082P08AtanMagnitude = q11EdgeS004G004082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P08AtanMagnitude q11EdgeS004G004082P08AtanReduced q11EdgeS004G004082P08AtanShifted q11EdgeS004G004082P08AtanPositive
    q11EdgeS004G004082P08AtanReduced_exact q11EdgeS004G004082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P08AtanMagnitude = N3.frac (327059561705656408999) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (1 : Int) * 200405774737500000000 < (327059561705656408999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126653786968156408998 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P08AtanShifted.lo = N3.frac (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4261476b8c1cecdb
  have hBridge24 : q11EdgeS004G004082P08AtanShifted.hi = N3.frac (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef4d1f4374b5f22d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (147380673318417787844492349451255360800110885220247807628538281456988007705573887432141776615255063603082278217375283011882422615410472505821531697691683145018348796928630821 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P08AtanShifted.hi) = N3.frac (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (736903366590866763193346163072688785558985324516854682863425315955508119436694115952472291062673362765625998158780447345000523922980208978182787459801284357757736213825773383 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P08AtanShifted.lo) = N3.frac (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P08AtanPositive.lo = N3.frac (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae3a52a24f4f59dd
  have hBridge46 : q11EdgeS004G004082P08AtanPositive.hi = N3.frac (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9421ee5c9acfc265
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P08AtanShifted.hi) = q11EdgeS004G004082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P08AtanShifted.lo) = q11EdgeS004G004082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P08AtanValue_exact : atanI q11EdgeS004G004082P08AtanArgument = q11EdgeS004G004082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P08AtanArgument q11EdgeS004G004082P08AtanMagnitude q11EdgeS004G004082P08AtanPositive q11EdgeS004G004082P08AtanValue
    q11EdgeS004G004082P08AtanMagnitude_exact q11EdgeS004G004082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P08AtanArgument = N3.frac (327059561705656408999) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (327059561705656408999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327059561705656408999 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P08AtanPositive.lo = N3.frac (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae3a52a24f4f59dd
  have hBridge10 : q11EdgeS004G004082P08AtanPositive.hi = N3.frac (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9421ee5c9acfc265
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1122661265737 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122654086629558162569476444293767655685191081604458267400424723419398923364608610402539706237664153341677929320769194261485133151462502895791473790631752464916470226030166016 rfl
  have hInt13 : (273735199017227610882288898328115520234969711396696311605785033573423213279602506251651058797470160969402754982585682341030835847493747410671264156464952203045013380019478491 : Int) * 1099511627776 < ((1122661265737 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145436604157135856584603791876412714881351901966468738858256839627674434560934235642400114323827397128979690109277975554169760159645510795276132618938141935083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P08AtanPositive.lo) = N3.frac (1122661265737) 1099511627776 := root129_rdn_cert (1122661265737 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1122661265739 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 616613741785225447884758896521548127815221870930379325752024464190373433801389122330183909591297711231831159479809258679678835144811040824185052883988715764090917203803635711 rfl
  have hInt17 : (1368675995087360230447262343093832970095269664472120422572354833785821160645654891542668719949091331247922663355061668181332208877292069849672564143759592724835764831154020537 : Int) * 1099511627776 ≤ (1122661265739 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 723839712148244647885642284329353725017493046924255705541383351044993355826325107894515193216160041121456937670426590398595631410729027631152979163860756235909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS004G004082P08AtanPositive.hi) = N3.frac (1122661265739) 1099511627776 := root129_rup_cert (1122661265739 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P08AtanValue.lo = N3.frac (1122661265737) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G004082P08AtanValue.hi = N3.frac (1122661265739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122661265737 : Int) * 1099511627776 = (1122661265737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P08AtanPositive.lo) = q11EdgeS004G004082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1122661265739 : Int) * 1099511627776 = (1122661265739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P08AtanPositive.hi) = q11EdgeS004G004082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P08 : EV := ⟨⟨((-261339716613 : Rat) / 1099511627776), ((-65334929151 : Rat) / 274877906944)⟩, ⟨((284624235943 : Rat) / 2199023255552), ((284624235957 : Rat) / 2199023255552)⟩, ⟨((1122661265737 : Rat) / 1099511627776), ((1122661265739 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G004082P08AtU_exact : edge q11EdgeS004G004082P08U q11EdgeS004G004082Y = q11EdgeS004G004082P08 := by
  refine q11Edge082_exact q11EdgeS004G004082P08U q11EdgeS004G004082Y q11EdgeS004G004082P08LogArgument q11EdgeS004G004082P08AtanArgument q11EdgeS004G004082P08LogValue q11EdgeS004G004082P08AtanValue q11EdgeS004G004082P08
    q11EdgeS004G004082P08LogArgument_exact q11EdgeS004G004082P08AtanArgument_exact q11EdgeS004G004082P08LogValue_exact q11EdgeS004G004082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P08U = N3.frac (327059561705656408999) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (327059561705656408999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327059561705656408999 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P08LogValue.lo = N3.frac (284624235943) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G004082P08LogValue.hi = N3.frac (284624235957) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (284624235943 : Int) * (2199023255552 : Int) = (284624235943 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.lo) = N3.frac (284624235943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (284624235957 : Int) * (2199023255552 : Int) = (284624235957 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.hi) = N3.frac (284624235957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P08AtanValue.lo = N3.frac (1122661265737) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G004082P08AtanValue.hi = N3.frac (1122661265739) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((284624235943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1914399019609 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1914399019609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (327059561705656408999 : Int) * (-1914399019609 : Int) * (741087387581197838530128117760000 : Int) = (-626122504283057869217493125061391 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.lo) - (1 : Rat))) = N3.frac (-626122504283057869217493125061391) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (1122661265737 : Int) * (2315898086191243245406650368 : Int) = (1406173754548786555743984375 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.lo) = N3.frac (1406173754548786555743984375) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7337498886942552856733941760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-626122504283057869217493125061391 : Int) * 2315898086191243245406650368 + (1406173754548786555743984375 : Int) * 741087387581197838530128117760000) * (7337498886942552856733941760000 : Int) = (-1744028740865803677023941832291 : Int) * 741087387581197838530128117760000 * 2315898086191243245406650368 := rfl
  have hBridge57 : ((q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.lo)) = N3.frac (-1744028740865803677023941832291) (7337498886942552856733941760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((284624235957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1914399019595 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1914399019595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (148217477516239567706025623552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (327059561705656408999 : Int) * (-1914399019595 : Int) * (148217477516239567706025623552000 : Int) = (-125224500855695807070722787067081 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.hi) - (1 : Rat))) = N3.frac (-125224500855695807070722787067081) (148217477516239567706025623552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (1122661265739 : Int) * (2315898086191243245406650368 : Int) = (1406173754551291627928203125 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.hi) = N3.frac (1406173754551291627928203125) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (148217477516239567706025623552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (148217477516239567706025623552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-125224500855695807070722787067081 : Int) * 2315898086191243245406650368 + (1406173754551291627928203125 : Int) * 148217477516239567706025623552000) * (148217477516239567706025623552000 : Int) = (-35229380564413142883317787067081 : Int) * 148217477516239567706025623552000 * 2315898086191243245406650368 := rfl
  have hBridge77 : ((q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.hi)) = N3.frac (-35229380564413142883317787067081) (148217477516239567706025623552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7337498886942552856733941760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-261339716613 : Int) * 7337498886942552856733941760000 ≤ (-1744028740865803677023941832291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4282197090581472950629049565184 rfl
  have hInt80 : (-1744028740865803677023941832291 : Int) * 1099511627776 < ((-261339716613 : Int)+1) * 7337498886942552856733941760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3055301796361079906104892194815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.lo))) = N3.frac (-261339716613) 1099511627776 := root129_rdn_cert (-261339716613 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (148217477516239567706025623552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-261339716604 : Int)-1) * 148217477516239567706025623552000 < (-35229380564413142883317787067081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83935559775636316327702266118143 rfl
  have hInt84 : (-35229380564413142883317787067081 : Int) * 1099511627776 ≤ (-261339716604 : Int) * 148217477516239567706025623552000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64281917740603251378323357433856 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.hi))) = N3.frac (-261339716604) 1099511627776 := root129_rup_cert (-261339716604 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P08.g.lo = N3.frac (-261339716613) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-261339716613 : Int) * 1099511627776 = (-261339716613 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.lo))) = q11EdgeS004G004082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P08.g.hi = N3.frac (-65334929151) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-261339716604 : Int) * 274877906944 = (-65334929151 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P08AtanValue.hi))) = q11EdgeS004G004082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P08.l.lo = N3.frac (284624235943) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (284624235943 : Int) * 2199023255552 = (284624235943 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.lo) = q11EdgeS004G004082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P08.l.hi = N3.frac (284624235957) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (284624235957 : Int) * 2199023255552 = (284624235957 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P08LogValue.hi) = q11EdgeS004G004082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P08.a.lo = N3.frac (1122661265737) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1122661265737 : Int) * 1099511627776 = (1122661265737 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G004082P08AtanValue.lo = q11EdgeS004G004082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P08.a.hi = N3.frac (1122661265739) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1122661265739 : Int) * 1099511627776 = (1122661265739 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G004082P08AtanValue.hi = q11EdgeS004G004082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P08_exact : edge (q11EdgeS004G004082X - pinnedEdge 8) q11EdgeS004G004082Y = q11EdgeS004G004082P08 := by
  rw [q11EdgeS004G004082P08U_exact]
  exact q11EdgeS004G004082P08AtU_exact

end Li2Lean.P0.Q11Data
end
