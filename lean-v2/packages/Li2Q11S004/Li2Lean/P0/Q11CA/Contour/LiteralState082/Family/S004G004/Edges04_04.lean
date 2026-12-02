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
def q11EdgeS004G004082P04U : Rat := ((495563324844616411499 : Rat) / 337007526277920005000)
def q11EdgeS004G004082P04LogArgument : Rat := ((285745483479188402682075657925448099427001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082P04AtanArgument : Rat := ((495563324844616411499 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082P04U_exact : q11EdgeS004G004082X - pinnedEdge 4 = q11EdgeS004G004082P04U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (24 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (495563324844616411499 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 4) = N3.frac (495563324844616411499) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P04U = N3.frac (495563324844616411499) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (495563324844616411499 : Int) * 337007526277920005000 = (495563324844616411499 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 4) = q11EdgeS004G004082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P04LogArgument_exact : q11EdgeS004G004082P04U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P04LogArgument := by
  have hBridge1 : q11EdgeS004G004082P04U = N3.frac (495563324844616411499) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495563324844616411499 : Int) * (495563324844616411499 : Int) * (113574072767962942699154789179200025000000 : Int) = (245583008931050809488169407925448099427001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082P04U * q11EdgeS004G004082P04U) = N3.frac (245583008931050809488169407925448099427001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04U ^ 2) = (q11EdgeS004G004082P04U * q11EdgeS004G004082P04U) := pow_two q11EdgeS004G004082P04U
  have hBridge8 : (q11EdgeS004G004082P04U ^ 2) = N3.frac (245583008931050809488169407925448099427001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((245583008931050809488169407925448099427001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (285745483479188402682075657925448099427001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P04U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (285745483479188402682075657925448099427001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P04LogArgument = N3.frac (285745483479188402682075657925448099427001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285745483479188402682075657925448099427001 : Int) * 113574072767962942699154789179200025000000 = (285745483479188402682075657925448099427001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082P04U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P04AtanArgument_exact : q11EdgeS004G004082P04U / q11EdgeS004G004082Y = q11EdgeS004G004082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P04U = N3.frac (495563324844616411499) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (495563324844616411499 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (495563324844616411499 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P04U / q11EdgeS004G004082Y) = N3.frac (495563324844616411499) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P04AtanArgument = N3.frac (495563324844616411499) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (495563324844616411499 : Int) * 200405774737500000000 = (495563324844616411499 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P04U / q11EdgeS004G004082Y) = q11EdgeS004G004082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P04LogK : Int := 1
def q11EdgeS004G004082P04LogDown : Rat := ((345788076905 : Rat) / 274877906944)
def q11EdgeS004G004082P04LogUp : Rat := ((1383152307621 : Rat) / 1099511627776)
def q11EdgeS004G004082P04LogY : Rat := ((70910169961 : Rat) / 620665983849)
theorem q11EdgeS004G004082P04LogK_exact : logRed q11EdgeS004G004082P04LogArgument = q11EdgeS004G004082P04LogK := by
  have hBridge1 : q11EdgeS004G004082P04LogArgument = N3.frac (285745483479188402682075657925448099427001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (50670519730159377783039241313783554573001 : Int) * 285745483479188402682075657925448099427001 + (-127483956554214170130786306443105161846453 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P04LogArgument.num = (285745483479188402682075657925448099427001 : Int) ∧ q11EdgeS004G004082P04LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (50670519730159377783039241313783554573001) (-127483956554214170130786306443105161846453) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 285745483479188402682075657925448099427001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (285745483479188402682075657925448099427001 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 285745483479188402682075657925448099427001 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (227148145535925885398309578358400050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285745483479188402682075657925448099427001 : Int) * 1 * (227148145535925885398309578358400050000000 : Int) = (285745483479188402682075657925448099427001 : Int) * 113574072767962942699154789179200025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P04LogArgument / pow2z (1 : Int)) = N3.frac (285745483479188402682075657925448099427001) (227148145535925885398309578358400050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (227148145535925885398309578358400050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227148145535925885398309578358400049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (285745483479188402682075657925448099427001 : Int) * 3 ≤ (4 : Int) * 227148145535925885398309578358400050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51356131706138333547011339657255901718997 rfl
  have hBridge42 : (q11EdgeS004G004082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (227148145535925885398309578358400050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227148145535925885398309578358400049999999 rfl
  have hInt45 : (2 : Int) * 227148145535925885398309578358400050000000 ≤ (285745483479188402682075657925448099427001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402940159365713437249607817059544198281003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 285745483479188402682075657925448099427001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G004082P04LogDown_exact : rdn (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK) = q11EdgeS004G004082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogArgument = N3.frac (285745483479188402682075657925448099427001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227148145535925885398309578358400050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (285745483479188402682075657925448099427001 : Int) * 1 * (227148145535925885398309578358400050000000 : Int) = (285745483479188402682075657925448099427001 : Int) * 113574072767962942699154789179200025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK) = N3.frac (285745483479188402682075657925448099427001) (227148145535925885398309578358400050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (227148145535925885398309578358400050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1383152307620 : Int) * 227148145535925885398309578358400050000000 ≤ (285745483479188402682075657925448099427001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223066450386814710425354486563981395979776 rfl
  have hInt18 : (285745483479188402682075657925448099427001 : Int) * 1099511627776 < ((1383152307620 : Int)+1) * 227148145535925885398309578358400050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4081695149111174972955091794418654020223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK)) = N3.frac (1383152307620) 1099511627776 := root129_rdn_cert (1383152307620 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P04LogDown = N3.frac (345788076905) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1383152307620 : Int) * 274877906944 = (345788076905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK)) = q11EdgeS004G004082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P04LogUp_exact : rup (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK) = q11EdgeS004G004082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogArgument = N3.frac (285745483479188402682075657925448099427001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227148145535925885398309578358400050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (285745483479188402682075657925448099427001 : Int) * 1 * (227148145535925885398309578358400050000000 : Int) = (285745483479188402682075657925448099427001 : Int) * 113574072767962942699154789179200025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK) = N3.frac (285745483479188402682075657925448099427001) (227148145535925885398309578358400050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (227148145535925885398309578358400050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1383152307621 : Int)-1) * 227148145535925885398309578358400050000000 < (285745483479188402682075657925448099427001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223066450386814710425354486563981395979775 rfl
  have hInt18 : (285745483479188402682075657925448099427001 : Int) * 1099511627776 ≤ (1383152307621 : Int) * 227148145535925885398309578358400050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4081695149111174972955091794418654020224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK)) = N3.frac (1383152307621) 1099511627776 := root129_rup_cert (1383152307621 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P04LogUp = N3.frac (1383152307621) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1383152307621 : Int) * 1099511627776 = (1383152307621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P04LogArgument / pow2z q11EdgeS004G004082P04LogK)) = q11EdgeS004G004082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P04LogY_exact : logCoordinate q11EdgeS004G004082P04LogDown = q11EdgeS004G004082P04LogY := by
  have hBridge1 : q11EdgeS004G004082P04LogDown = N3.frac (345788076905) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((345788076905 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (70910169961 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P04LogDown - (1 : Rat)) = N3.frac (70910169961) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((345788076905 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (620665983849 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P04LogDown + (1 : Rat)) = N3.frac (620665983849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70910169961 : Int) * 274877906944 * (620665983849 : Int) = (70910169961 : Int) * 274877906944 * (620665983849 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P04LogDown - (1 : Rat)) / (q11EdgeS004G004082P04LogDown + (1 : Rat))) = N3.frac (70910169961) (620665983849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P04LogDown = ((q11EdgeS004G004082P04LogDown - (1 : Rat)) / (q11EdgeS004G004082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P04LogDown = N3.frac (70910169961) (620665983849) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt23 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70910169961 : Int) * 620665983849 = (70910169961 : Int) * 620665983849 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P04LogDown = q11EdgeS004G004082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P04LogH0 : Rat := ((1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564 : Rat) / 1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795)
def q11EdgeS004G004082P04LogH1 : Rat := ((949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489 : Rat) / 2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795)
def q11EdgeS004G004082P04LogH2 : Rat := ((1481114475347055742258494274257955949384510518676444099476314550582989344 : Rat) / 7336469892943923642685493506893825296083105373109647698778859444886164795)
def q11EdgeS004G004082P04LogH3 : Rat := ((549713745366922890285142710628625593567680915037 : Rat) / 3808914701791045025403033230158303957512679239759)
def q11EdgeS004G004082P04LogH4 : Rat := ((158620117348696280669500 : Rat) / 1412496299526572805800937)
def q11EdgeS004G004082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P04LogP1 : Rat := ((5028252203897906741521 : Rat) / 385226263507247128854801)
def q11EdgeS004G004082P04LogP2 : Rat := ((25283320226004156312089276157994859905393441 : Rat) / 148399274095755000989728567408765089253740749601)
def q11EdgeS004G004082P04LogP3 : Rat := ((127130910648261920542382643658503856676643619920719237941795763761 : Rat) / 57167297867095508904042806547224612696751470439815436613861242427684401)
def q11EdgeS004G004082P04LogP4 : Rat := ((639246281650670861815024745681192209563282412742787866435302750202331920376921005820481 : Rat) / 22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201)
def q11EdgeS004G004082P04LogP5 : Rat := ((3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601 : Rat) / 8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001)
def q11EdgeS004G004082P04LogP6 : Rat := ((16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121 : Rat) / 3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801)
theorem q11EdgeS004G004082P04LogH6_exact : hsum (q11EdgeS004G004082P04LogY ^ 2) 6 0 = q11EdgeS004G004082P04LogH6 := by
  have hBridge1 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt2 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge6 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge8 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P04LogH5_exact : hsum (q11EdgeS004G004082P04LogY ^ 2) 5 1 = q11EdgeS004G004082P04LogH5 := by
  have hBridge1 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt2 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge6 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge8 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5028252203897906741521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 385226263507247128854801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH6)) = q11EdgeS004G004082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 5 0 q11EdgeS004G004082P04LogH6 q11EdgeS004G004082P04LogH5 q11EdgeS004G004082P04LogH6_exact hBridge32
theorem q11EdgeS004G004082P04LogH4_exact : hsum (q11EdgeS004G004082P04LogY ^ 2) 4 2 = q11EdgeS004G004082P04LogH4 := by
  have hBridge1 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt2 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge6 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge8 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogH4 = N3.frac (158620117348696280669500) (1412496299526572805800937) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4237488898579718417402811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5028252203897906741521 : Int) * (1 : Int) * (4237488898579718417402811 : Int) = (5028252203897906741521 : Int) * 385226263507247128854801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH5) = N3.frac (5028252203897906741521) (4237488898579718417402811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4237488898579718417402811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1412496299526572805800937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4237488898579718417402811 + (5028252203897906741521 : Int) * 9) * (1412496299526572805800937 : Int) = (158620117348696280669500 : Int) * 9 * 4237488898579718417402811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH5)) = N3.frac (158620117348696280669500) (1412496299526572805800937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1412496299526572805800937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1412496299526572805800937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158620117348696280669500 : Int) * 1412496299526572805800937 = (158620117348696280669500 : Int) * 1412496299526572805800937 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH5)) = q11EdgeS004G004082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 4 1 q11EdgeS004G004082P04LogH5 q11EdgeS004G004082P04LogH4 q11EdgeS004G004082P04LogH5_exact hBridge32
theorem q11EdgeS004G004082P04LogH3_exact : hsum (q11EdgeS004G004082P04LogY ^ 2) 3 3 = q11EdgeS004G004082P04LogH3 := by
  have hBridge1 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt2 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge6 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge8 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogH3 = N3.frac (549713745366922890285142710628625593567680915037) (3808914701791045025403033230158303957512679239759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P04LogH4 = N3.frac (158620117348696280669500) (1412496299526572805800937) := rfl
  have hInt19 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1412496299526572805800937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544130671684435003629004747165471993930382748537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5028252203897906741521 : Int) * (158620117348696280669500 : Int) * (544130671684435003629004747165471993930382748537 : Int) = (797581954641126665162566209021942805328309500 : Int) * 385226263507247128854801 * 1412496299526572805800937 := rfl
  have hBridge23 : ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH4) = N3.frac (797581954641126665162566209021942805328309500) (544130671684435003629004747165471993930382748537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544130671684435003629004747165471993930382748537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3808914701791045025403033230158303957512679239759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 544130671684435003629004747165471993930382748537 + (797581954641126665162566209021942805328309500 : Int) * 7) * (3808914701791045025403033230158303957512679239759 : Int) = (549713745366922890285142710628625593567680915037 : Int) * 7 * 544130671684435003629004747165471993930382748537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH4)) = N3.frac (549713745366922890285142710628625593567680915037) (3808914701791045025403033230158303957512679239759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3808914701791045025403033230158303957512679239759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3808914701791045025403033230158303957512679239759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (549713745366922890285142710628625593567680915037 : Int) * 3808914701791045025403033230158303957512679239759 = (549713745366922890285142710628625593567680915037 : Int) * 3808914701791045025403033230158303957512679239759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH4)) = q11EdgeS004G004082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 3 2 q11EdgeS004G004082P04LogH4 q11EdgeS004G004082P04LogH3 q11EdgeS004G004082P04LogH4_exact hBridge32
theorem q11EdgeS004G004082P04LogH2_exact : hsum (q11EdgeS004G004082P04LogY ^ 2) 2 4 = q11EdgeS004G004082P04LogH2 := by
  have hBridge1 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt2 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge6 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge8 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogH2 = N3.frac (1481114475347055742258494274257955949384510518676444099476314550582989344) (7336469892943923642685493506893825296083105373109647698778859444886164795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P04LogH3 = N3.frac (549713745366922890285142710628625593567680915037) (3808914701791045025403033230158303957512679239759) := rfl
  have hInt19 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3808914701791045025403033230158303957512679239759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1467293978588784728537098701378765059216621074621929539755771888977232959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5028252203897906741521 : Int) * (549713745366922890285142710628625593567680915037 : Int) * (1467293978588784728537098701378765059216621074621929539755771888977232959 : Int) = (2764099351654202744279114575838178033577888810902911944108532321151277 : Int) * 385226263507247128854801 * 3808914701791045025403033230158303957512679239759 := rfl
  have hBridge23 : ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH3) = N3.frac (2764099351654202744279114575838178033577888810902911944108532321151277) (1467293978588784728537098701378765059216621074621929539755771888977232959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1467293978588784728537098701378765059216621074621929539755771888977232959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7336469892943923642685493506893825296083105373109647698778859444886164795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1467293978588784728537098701378765059216621074621929539755771888977232959 + (2764099351654202744279114575838178033577888810902911944108532321151277 : Int) * 5) * (7336469892943923642685493506893825296083105373109647698778859444886164795 : Int) = (1481114475347055742258494274257955949384510518676444099476314550582989344 : Int) * 5 * 1467293978588784728537098701378765059216621074621929539755771888977232959 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH3)) = N3.frac (1481114475347055742258494274257955949384510518676444099476314550582989344) (7336469892943923642685493506893825296083105373109647698778859444886164795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7336469892943923642685493506893825296083105373109647698778859444886164795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7336469892943923642685493506893825296083105373109647698778859444886164795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1481114475347055742258494274257955949384510518676444099476314550582989344 : Int) * 7336469892943923642685493506893825296083105373109647698778859444886164795 = (1481114475347055742258494274257955949384510518676444099476314550582989344 : Int) * 7336469892943923642685493506893825296083105373109647698778859444886164795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH3)) = q11EdgeS004G004082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 2 3 q11EdgeS004G004082P04LogH3 q11EdgeS004G004082P04LogH2 q11EdgeS004G004082P04LogH3_exact hBridge32
theorem q11EdgeS004G004082P04LogH1_exact : hsum (q11EdgeS004G004082P04LogY ^ 2) 1 5 = q11EdgeS004G004082P04LogH1 := by
  have hBridge1 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt2 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge6 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge8 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogH1 = N3.frac (949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489) (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P04LogH2 = N3.frac (1481114475347055742258494274257955949384510518676444099476314550582989344) (7336469892943923642685493506893825296083105373109647698778859444886164795) := rfl
  have hInt19 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7336469892943923642685493506893825296083105373109647698778859444886164795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5028252203897906741521 : Int) * (1481114475347055742258494274257955949384510518676444099476314550582989344 : Int) * (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) = (7447417124888924897953534337132929807852418446333304532732445320349755883925536324762505352224 : Int) * 385226263507247128854801 * 7336469892943923642685493506893825296083105373109647698778859444886164795 := rfl
  have hBridge23 : ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH2) = N3.frac (7447417124888924897953534337132929807852418446333304532732445320349755883925536324762505352224) (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 + (7447417124888924897953534337132929807852418446333304532732445320349755883925536324762505352224 : Int) * 3) * (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) = (949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489 : Int) * 3 * 2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH2)) = N3.frac (949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489) (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489 : Int) * 2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 = (949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489 : Int) * 2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH2)) = q11EdgeS004G004082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 1 4 q11EdgeS004G004082P04LogH2 q11EdgeS004G004082P04LogH1 q11EdgeS004G004082P04LogH2_exact hBridge32
theorem q11EdgeS004G004082P04LogH0_exact : hsum (q11EdgeS004G004082P04LogY ^ 2) 0 6 = q11EdgeS004G004082P04LogH0 := by
  have hBridge1 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt2 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge6 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge8 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P04LogH0 = N3.frac (1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564) (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P04LogH1 = N3.frac (949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489) (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795) := rfl
  have hInt19 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5028252203897906741521 : Int) * (949514378522289279082811694914915169444754697738501264197899601217895505043278968506961609662489 : Int) * (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) = (4774397766437452313797715878040685730818588740836491373092908635678779724879530959785180575315312278049553606572505769 : Int) * 385226263507247128854801 * 2826200884192201062554574481733346718910706837876503878995501467692637247478060296546597312930795 := rfl
  have hBridge23 : ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH1) = N3.frac (4774397766437452313797715878040685730818588740836491373092908635678779724879530959785180575315312278049553606572505769) (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 + (4774397766437452313797715878040685730818588740836491373092908635678779724879530959785180575315312278049553606572505769 : Int) * 1) * (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) = (1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564 : Int) * 1 * 1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH1)) = N3.frac (1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564) (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564 : Int) * 1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 = (1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564 : Int) * 1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P04LogY ^ 2) * q11EdgeS004G004082P04LogH1)) = q11EdgeS004G004082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 0 5 q11EdgeS004G004082P04LogH1 q11EdgeS004G004082P04LogH0 q11EdgeS004G004082P04LogH1_exact hBridge32
theorem q11EdgeS004G004082P04LogP0_exact : (q11EdgeS004G004082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P04LogP0 := by
  have hBridge1 : q11EdgeS004G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P04LogP1_exact : (q11EdgeS004G004082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P04LogP1 := by
  have hBridge1 : q11EdgeS004G004082P04LogP1 = N3.frac (5028252203897906741521) (385226263507247128854801) := rfl
  have hBridge2 : q11EdgeS004G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt4 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge8 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge10 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5028252203897906741521 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 1 * 385226263507247128854801 := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogP0 * (q11EdgeS004G004082P04LogY ^ 2)) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5028252203897906741521 : Int) * 385226263507247128854801 = (5028252203897906741521 : Int) * 385226263507247128854801 := rfl
  have hBridge19 : (q11EdgeS004G004082P04LogP0 * (q11EdgeS004G004082P04LogY ^ 2)) = q11EdgeS004G004082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 0 q11EdgeS004G004082P04LogP0 q11EdgeS004G004082P04LogP1 q11EdgeS004G004082P04LogP0_exact hBridge19
theorem q11EdgeS004G004082P04LogP2_exact : (q11EdgeS004G004082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P04LogP2 := by
  have hBridge1 : q11EdgeS004G004082P04LogP2 = N3.frac (25283320226004156312089276157994859905393441) (148399274095755000989728567408765089253740749601) := rfl
  have hBridge2 : q11EdgeS004G004082P04LogP1 = N3.frac (5028252203897906741521) (385226263507247128854801) := rfl
  have hBridge3 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt4 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge8 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge10 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge9.trans hBridge8
  have hInt11 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148399274095755000989728567408765089253740749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5028252203897906741521 : Int) * (5028252203897906741521 : Int) * (148399274095755000989728567408765089253740749601 : Int) = (25283320226004156312089276157994859905393441 : Int) * 385226263507247128854801 * 385226263507247128854801 := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogP1 * (q11EdgeS004G004082P04LogY ^ 2)) = N3.frac (25283320226004156312089276157994859905393441) (148399274095755000989728567408765089253740749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148399274095755000989728567408765089253740749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148399274095755000989728567408765089253740749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25283320226004156312089276157994859905393441 : Int) * 148399274095755000989728567408765089253740749601 = (25283320226004156312089276157994859905393441 : Int) * 148399274095755000989728567408765089253740749601 := rfl
  have hBridge19 : (q11EdgeS004G004082P04LogP1 * (q11EdgeS004G004082P04LogY ^ 2)) = q11EdgeS004G004082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 1 q11EdgeS004G004082P04LogP1 q11EdgeS004G004082P04LogP2 q11EdgeS004G004082P04LogP1_exact hBridge19
theorem q11EdgeS004G004082P04LogP3_exact : (q11EdgeS004G004082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P04LogP3 := by
  have hBridge1 : q11EdgeS004G004082P04LogP3 = N3.frac (127130910648261920542382643658503856676643619920719237941795763761) (57167297867095508904042806547224612696751470439815436613861242427684401) := rfl
  have hBridge2 : q11EdgeS004G004082P04LogP2 = N3.frac (25283320226004156312089276157994859905393441) (148399274095755000989728567408765089253740749601) := rfl
  have hBridge3 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt4 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge8 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge10 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge9.trans hBridge8
  have hInt11 : (148399274095755000989728567408765089253740749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57167297867095508904042806547224612696751470439815436613861242427684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25283320226004156312089276157994859905393441 : Int) * (5028252203897906741521 : Int) * (57167297867095508904042806547224612696751470439815436613861242427684401 : Int) = (127130910648261920542382643658503856676643619920719237941795763761 : Int) * 148399274095755000989728567408765089253740749601 * 385226263507247128854801 := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogP2 * (q11EdgeS004G004082P04LogY ^ 2)) = N3.frac (127130910648261920542382643658503856676643619920719237941795763761) (57167297867095508904042806547224612696751470439815436613861242427684401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57167297867095508904042806547224612696751470439815436613861242427684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57167297867095508904042806547224612696751470439815436613861242427684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127130910648261920542382643658503856676643619920719237941795763761 : Int) * 57167297867095508904042806547224612696751470439815436613861242427684401 = (127130910648261920542382643658503856676643619920719237941795763761 : Int) * 57167297867095508904042806547224612696751470439815436613861242427684401 := rfl
  have hBridge19 : (q11EdgeS004G004082P04LogP2 * (q11EdgeS004G004082P04LogY ^ 2)) = q11EdgeS004G004082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 2 q11EdgeS004G004082P04LogP2 q11EdgeS004G004082P04LogP3 q11EdgeS004G004082P04LogP2_exact hBridge19
theorem q11EdgeS004G004082P04LogP4_exact : (q11EdgeS004G004082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P04LogP4 := by
  have hBridge1 : q11EdgeS004G004082P04LogP4 = N3.frac (639246281650670861815024745681192209563282412742787866435302750202331920376921005820481) (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201) := rfl
  have hBridge2 : q11EdgeS004G004082P04LogP3 = N3.frac (127130910648261920542382643658503856676643619920719237941795763761) (57167297867095508904042806547224612696751470439815436613861242427684401) := rfl
  have hBridge3 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt4 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge8 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge10 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge9.trans hBridge8
  have hInt11 : (57167297867095508904042806547224612696751470439815436613861242427684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127130910648261920542382643658503856676643619920719237941795763761 : Int) * (5028252203897906741521 : Int) * (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 : Int) = (639246281650670861815024745681192209563282412742787866435302750202331920376921005820481 : Int) * 57167297867095508904042806547224612696751470439815436613861242427684401 * 385226263507247128854801 := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogP3 * (q11EdgeS004G004082P04LogY ^ 2)) = N3.frac (639246281650670861815024745681192209563282412742787866435302750202331920376921005820481) (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (639246281650670861815024745681192209563282412742787866435302750202331920376921005820481 : Int) * 22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 = (639246281650670861815024745681192209563282412742787866435302750202331920376921005820481 : Int) * 22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 := rfl
  have hBridge19 : (q11EdgeS004G004082P04LogP3 * (q11EdgeS004G004082P04LogY ^ 2)) = q11EdgeS004G004082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 3 q11EdgeS004G004082P04LogP3 q11EdgeS004G004082P04LogP4 q11EdgeS004G004082P04LogP3_exact hBridge19
theorem q11EdgeS004G004082P04LogP5_exact : (q11EdgeS004G004082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P04LogP5 := by
  have hBridge1 : q11EdgeS004G004082P04LogP5 = N3.frac (3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601) (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001) := rfl
  have hBridge2 : q11EdgeS004G004082P04LogP4 = N3.frac (639246281650670861815024745681192209563282412742787866435302750202331920376921005820481) (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201) := rfl
  have hBridge3 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt4 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge8 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge10 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge9.trans hBridge8
  have hInt11 : (22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (639246281650670861815024745681192209563282412742787866435302750202331920376921005820481 : Int) * (5028252203897906741521 : Int) * (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 : Int) = (3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601 : Int) * 22022344552147021266659021935584519887615897437998731524640271176825744785543326986077381659201 * 385226263507247128854801 := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogP4 * (q11EdgeS004G004082P04LogY ^ 2)) = N3.frac (3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601) (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601 : Int) * 8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 = (3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601 : Int) * 8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 := rfl
  have hBridge19 : (q11EdgeS004G004082P04LogP4 * (q11EdgeS004G004082P04LogY ^ 2)) = q11EdgeS004G004082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 4 q11EdgeS004G004082P04LogP4 q11EdgeS004G004082P04LogP5 q11EdgeS004G004082P04LogP4_exact hBridge19
theorem q11EdgeS004G004082P04LogP6_exact : (q11EdgeS004G004082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P04LogP6 := by
  have hBridge1 : q11EdgeS004G004082P04LogP6 = N3.frac (16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121) (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801) := rfl
  have hBridge2 : q11EdgeS004G004082P04LogP5 = N3.frac (3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601) (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001) := rfl
  have hBridge3 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hInt4 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge8 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge10 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge9.trans hBridge8
  have hInt11 : (8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3214291524543527783135676042706959196637593474168535447435944472121092632567779315955136973236728969794891601 : Int) * (5028252203897906741521 : Int) * (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 : Int) = (16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121 : Int) * 8483585505492776673864326432267788274831099473243155470998835464170786359506659920583294767078610079278513944394674001 * 385226263507247128854801 := rfl
  have hBridge15 : (q11EdgeS004G004082P04LogP5 * (q11EdgeS004G004082P04LogY ^ 2)) = N3.frac (16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121) (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121 : Int) * 3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 = (16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121 : Int) * 3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 := rfl
  have hBridge19 : (q11EdgeS004G004082P04LogP5 * (q11EdgeS004G004082P04LogY ^ 2)) = q11EdgeS004G004082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04LogY ^ 2) 5 q11EdgeS004G004082P04LogP5 q11EdgeS004G004082P04LogP6 q11EdgeS004G004082P04LogP5_exact hBridge19
def q11EdgeS004G004082P04LogPositive : QI := ⟨((253615069813 : Rat) / 274877906944), ((126807534907 : Rat) / 137438953472)⟩
theorem q11EdgeS004G004082P04LogPositive_exact : logPos q11EdgeS004G004082P04LogArgument q11EdgeS004G004082P04LogK = q11EdgeS004G004082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P04LogArgument q11EdgeS004G004082P04LogK q11EdgeS004G004082P04LogDown q11EdgeS004G004082P04LogUp q11EdgeS004G004082P04LogY q11EdgeS004G004082P04LogH0 q11EdgeS004G004082P04LogP6 q11EdgeS004G004082P04LogPositive
    q11EdgeS004G004082P04LogDown_exact q11EdgeS004G004082P04LogUp_exact q11EdgeS004G004082P04LogY_exact q11EdgeS004G004082P04LogH0_exact q11EdgeS004G004082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P04LogDown = N3.frac (345788076905) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G004082P04LogUp = N3.frac (1383152307621) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P04LogY = N3.frac (70910169961) (620665983849) := rfl
  have hBridge7 : q11EdgeS004G004082P04LogH0 = N3.frac (1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564) (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795) := rfl
  have hBridge8 : q11EdgeS004G004082P04LogP6 = N3.frac (16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121) (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (345788076905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345788076904 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (620665983849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620665983848 rfl
  have hInt15 : (0 : Int) * 620665983849 ≤ (70910169961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70910169961 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G004082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70910169961 : Int) * (1093501204304677125459719608019073514334143021140374776817943459870929695861567554101308009017070272452125509803889002564 : Int) * (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 : Int) = (77540356249802839793577637664036801431187651374345991463397813493936007856625793589206813531810973569860796135897540950592004780004 : Int) * 620665983849 * 1088726806538239673145921892141032828603324432399538285444850551235250916136688023141522828441754960174075956197316496795 := rfl
  have hBridge21 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0) = N3.frac (77540356249802839793577637664036801431187651374345991463397813493936007856625793589206813531810973569860796135897540950592004780004) (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (77540356249802839793577637664036801431187651374345991463397813493936007856625793589206813531810973569860796135897540950592004780004 : Int) * (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 : Int) = (155080712499605679587155275328073602862375302748691982926795626987872015713251587178413627063621947139721592271795081901184009560008 : Int) * 1 * 675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) = N3.frac (155080712499605679587155275328073602862375302748691982926795626987872015713251587178413627063621947139721592271795081901184009560008) (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2028398467944209067175307202654801831886097242551850537192136358399793151850761928556739639028801338474346460453207498131252956933883788637685602137135049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70910169961 : Int) * (16162268442256356174045115738321077275276559347629527412775102041720548787809348605312384983608633848345306044699601352165320865121 : Int) * (2028398467944209067175307202654801831886097242551850537192136358399793151850761928556739639028801338474346460453207498131252956933883788637685602137135049 : Int) = (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281 : Int) * 620665983849 * 3268099945425222721621740806758445930406623634207816850419688382363751543354578960788160515830385150227170526131991547287991346686030858728801 := rfl
  have hBridge31 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) = N3.frac (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281) (2028398467944209067175307202654801831886097242551850537192136358399793151850761928556739639028801338474346460453207498131252956933883788637685602137135049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (620665983849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (70910169961 : Int) * (70910169961 : Int) * (385226263507247128854801 : Int) = (5028252203897906741521 : Int) * 620665983849 * 620665983849 := rfl
  have hBridge36 : (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) = N3.frac (5028252203897906741521) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G004082P04LogY ^ 2) = (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogY) := pow_two q11EdgeS004G004082P04LogY
  have hBridge38 : (q11EdgeS004G004082P04LogY ^ 2) = N3.frac (5028252203897906741521) (385226263507247128854801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 385226263507247128854801 - (5028252203897906741521 : Int) * 1) * (385226263507247128854801 : Int) = (380198011303349222113280 : Int) * 1 * 385226263507247128854801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2)) = N3.frac (380198011303349222113280) (385226263507247128854801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2028398467944209067175307202654801831886097242551850537192136358399793151850761928556739639028801338474346460453207498131252956933883788637685602137135049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (385226263507247128854801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2001922342007297886440782718226268337858430081896575546225599337615601715252969138501040413236126782558314681016164015784618386560939898038197389329694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (380198011303349222113280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281 : Int) * 385226263507247128854801 * (2001922342007297886440782718226268337858430081896575546225599337615601715252969138501040413236126782558314681016164015784618386560939898038197389329694720 : Int) = (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281 : Int) * 2028398467944209067175307202654801831886097242551850537192136358399793151850761928556739639028801338474346460453207498131252956933883788637685602137135049 * (380198011303349222113280 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))) = N3.frac (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281) (2001922342007297886440782718226268337858430081896575546225599337615601715252969138501040413236126782558314681016164015784618386560939898038197389329694720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2001922342007297886440782718226268337858430081896575546225599337615601715252969138501040413236126782558314681016164015784618386560939898038197389329694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281 : Int) * (1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 : Int) = (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281 : Int) * 1 * 2001922342007297886440782718226268337858430081896575546225599337615601715252969138501040413236126782558314681016164015784618386560939898038197389329694720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2)))) = N3.frac (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281) (1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G004082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G004082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G004082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1383152307621 : Int) * 274877906944 - (345788076905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G004082P04LogUp - q11EdgeS004G004082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1383152307620 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345788076905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1383152307620 : Int) = (1 : Int) * 1099511627776 * (345788076905 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G004082P04LogUp - q11EdgeS004G004082P04LogDown) / q11EdgeS004G004082P04LogDown) = N3.frac (1) (1383152307620) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((155080712499605679587155275328073602862375302748691982926795626987872015713251587178413627063621947139721592271795081901184009560008 : Int) * 1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 - (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281 : Int) * 675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955) * (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 : Int) = (3537682709013742404178286433031702297898883657714864894867678707790314880585483426609814745852337458368307111623458540845218670741072207947483046134836047 : Int) * 675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 * 1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) = N3.frac (3537682709013742404178286433031702297898883657714864894867678707790314880585483426609814745852337458368307111623458540845218670741072207947483046134836047) (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G004082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3537682709013742404178286433031702297898883657714864894867678707790314880585483426609814745852337458368307111623458540845218670741072207947483046134836047 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344) * (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 : Int) = (6781773222634131828705267527692481018029366302697383236974361762941706460273551709052945006699061018730281603565585191400153814286312671085271289849421130128673961862299 : Int) * 15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) + ((q11EdgeS004G004082P04LogK : Rat) * L2.lo)) = N3.frac (6781773222634131828705267527692481018029366302697383236974361762941706460273551709052945006699061018730281603565585191400153814286312671085271289849421130128673961862299) (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (77074010167280968627970134651711331007549558153018158529685574498200666037239311832290055909590881128495115219122314607707807882596186074470599489193246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((155080712499605679587155275328073602862375302748691982926795626987872015713251587178413627063621947139721592271795081901184009560008 : Int) * 1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 + (1146069202195704930634090853886263590378475606619713071301991088447522227409753434467399526685952425293183150246209395070988317915829666830281 : Int) * 675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955) * (77074010167280968627970134651711331007549558153018158529685574498200666037239311832290055909590881128495115219122314607707807882596186074470599489193246720 : Int) = (17688413545245206678029570724476161480992902881492609717757829351932081030548335556070175758169666818951172231612442909364009600546293240696452999366043509 : Int) * 675735694522836412573677796127821801628089747387398921788970764013196992114356062047508146078895081948618665657662872256906730263955 * 1000961171003648943220391359113134168929215040948287773112799668807800857626484569250520206618063391279157340508082007892309193280469949019098694664847360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) = N3.frac (17688413545245206678029570724476161480992902881492609717757829351932081030548335556070175758169666818951172231612442909364009600546293240696452999366043509) (77074010167280968627970134651711331007549558153018158529685574498200666037239311832290055909590881128495115219122314607707807882596186074470599489193246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (77074010167280968627970134651711331007549558153018158529685574498200666037239311832290055909590881128495115219122314607707807882596186074470599489193246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1383152307620 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17688413545245206678029570724476161480992902881492609717757829351932081030548335556070175758169666818951172231612442909364009600546293240696452999366043509 : Int) * 1383152307620 + (1 : Int) * 77074010167280968627970134651711331007549558153018158529685574498200666037239311832290055909590881128495115219122314607707807882596186074470599489193246720) * (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 : Int) = (3537682709060186024407381391169134028005852320581562372428295904862919084490224480021216191679731997847331835171581281218881230322904114187057563736052913 : Int) * 77074010167280968627970134651711331007549558153018158529685574498200666037239311832290055909590881128495115219122314607707807882596186074470599489193246720 * 1383152307620 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) + ((q11EdgeS004G004082P04LogUp - q11EdgeS004G004082P04LogDown) / q11EdgeS004G004082P04LogDown)) = N3.frac (3537682709060186024407381391169134028005852320581562372428295904862919084490224480021216191679731997847331835171581281218881230322904114187057563736052913) (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G004082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3537682709060186024407381391169134028005852320581562372428295904862919084490224480021216191679731997847331835171581281218881230322904114187057563736052913 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344) * (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 : Int) = (6781773222656277872599324687197794855000917573085528561567966379442183219044817772891446736204047973345627908807189479787147977144158153511493175138487494042636383230821 : Int) * 15414802033456193725594026930342266201509911630603631705937114899640133207447862366458011181918176225699023043824462921541561576519237214894119897838649344 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) + ((q11EdgeS004G004082P04LogUp - q11EdgeS004G004082P04LogDown) / q11EdgeS004G004082P04LogDown)) + ((q11EdgeS004G004082P04LogK : Rat) * L2.hi)) = N3.frac (6781773222656277872599324687197794855000917573085528561567966379442183219044817772891446736204047973345627908807189479787147977144158153511493175138487494042636383230821) (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1014460279252 : Int) * 7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 ≤ (6781773222634131828705267527692481018029366302697383236974361762941706460273551709052945006699061018730281603565585191400153814286312671085271289849421130128673961862299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4420103999025016513449285400307988345439256248391981050259359273228136316330880451733773082088670741503856213963728761622871313708236496649838338563824139603317855617024 rfl
  have hInt114 : (6781773222634131828705267527692481018029366302697383236974361762941706460273551709052945006699061018730281603565585191400153814286312671085271289849421130128673961862299 : Int) * 1099511627776 < ((1014460279252 : Int)+1) * 7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2930246396871987483206191613443168557593958144557901316844749012504196489039384730026066539416196919828762043475151644538227918259325804458579123708175860396682144382975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) + ((q11EdgeS004G004082P04LogK : Rat) * L2.lo))) = N3.frac (1014460279252) 1099511627776 := root129_rdn_cert (1014460279252 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1014460279256 : Int)-1) * 7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 < (6781773222656277872599324687197794855000917573085528561567966379442183219044817772891446736204047973345627908807189479787147977144158153511493175138487494042636383230821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6718885582087537663957342169381145144649986247100431516734464132682373407679452295473707396338519783649693523693172974779700092548776513261492034078232472601347642884095 rfl
  have hInt118 : (6781773222656277872599324687197794855000917573085528561567966379442183219044817772891446736204047973345627908807189479787147977144158153511493175138487494042636383230821 : Int) * 1099511627776 ≤ (1014460279256 : Int) * 7350350395897003996655477013751156903033214392949882367104108285732332805370265181759839621504867661332618257438880406161099231967562301108417462272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631464813809466332698134844370011758383228145849450850369644153049959397690812886286132225166347877682924733745707431381399139418785787846925428193767527398652357115904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) + ((q11EdgeS004G004082P04LogUp - q11EdgeS004G004082P04LogDown) / q11EdgeS004G004082P04LogDown)) + ((q11EdgeS004G004082P04LogK : Rat) * L2.hi))) = N3.frac (1014460279256) 1099511627776 := root129_rup_cert (1014460279256 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G004082P04LogPositive.lo = N3.frac (253615069813) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G004082P04LogPositive.hi = N3.frac (126807534907) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1014460279252 : Int) * 274877906944 = (253615069813 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) + ((q11EdgeS004G004082P04LogK : Rat) * L2.lo))) = q11EdgeS004G004082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1014460279256 : Int) * 137438953472 = (126807534907 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P04LogY * q11EdgeS004G004082P04LogP6) / ((1 : Rat) - (q11EdgeS004G004082P04LogY ^ 2))))) + ((q11EdgeS004G004082P04LogUp - q11EdgeS004G004082P04LogDown) / q11EdgeS004G004082P04LogDown)) + ((q11EdgeS004G004082P04LogK : Rat) * L2.hi))) = q11EdgeS004G004082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G004082P04LogValue : QI := ⟨((253615069813 : Rat) / 274877906944), ((126807534907 : Rat) / 137438953472)⟩
theorem q11EdgeS004G004082P04LogValue_exact : logI q11EdgeS004G004082P04LogArgument = q11EdgeS004G004082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P04LogArgument q11EdgeS004G004082P04LogK q11EdgeS004G004082P04LogPositive q11EdgeS004G004082P04LogValue q11EdgeS004G004082P04LogK_exact q11EdgeS004G004082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P04LogArgument = N3.frac (285745483479188402682075657925448099427001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (285745483479188402682075657925448099427001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285745483479188402682075657925448099427000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P04LogPositive.lo = N3.frac (253615069813) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G004082P04LogPositive.hi = N3.frac (126807534907) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G004082P04LogValue.lo = N3.frac (253615069813) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G004082P04LogValue.hi = N3.frac (126807534907) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (253615069813 : Int) * 274877906944 = (253615069813 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G004082P04LogPositive.lo = q11EdgeS004G004082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (126807534907 : Int) * 137438953472 = (126807534907 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G004082P04LogPositive.hi = q11EdgeS004G004082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P04AtanMagnitude : Rat := ((495563324844616411499 : Rat) / 200405774737500000000)
def q11EdgeS004G004082P04AtanReduced : Rat := ((200405774737500000000 : Rat) / 495563324844616411499)
def q11EdgeS004G004082P04AtanRatio : Rat := ((-94751775369616411499 : Rat) / 1191532424426732822998)
def q11EdgeS004G004082P04AtanDown : Rat := ((-87434195357 : Rat) / 1099511627776)
def q11EdgeS004G004082P04AtanUp : Rat := ((-21858548839 : Rat) / 274877906944)
def q11EdgeS004G004082P04AtanIndex : Nat := 2
theorem q11EdgeS004G004082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P04AtanArgument = q11EdgeS004G004082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P04AtanArgument = N3.frac (495563324844616411499) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (495563324844616411499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495563324844616411499 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P04AtanMagnitude = N3.frac (495563324844616411499) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (495563324844616411499 : Int) * 200405774737500000000 = (495563324844616411499 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082P04AtanArgument = q11EdgeS004G004082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P04AtanMagnitude = q11EdgeS004G004082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P04AtanMagnitude = N3.frac (495563324844616411499) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (1 : Int) * 200405774737500000000 < (495563324844616411499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295157550107116411498 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200405774737500000000 * (495563324844616411499 : Int) = (200405774737500000000 : Int) * 1 * (495563324844616411499 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P04AtanMagnitude) = N3.frac (200405774737500000000) (495563324844616411499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P04AtanReduced = N3.frac (200405774737500000000) (495563324844616411499) := rfl
  have hInt14 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200405774737500000000 : Int) * 495563324844616411499 = (200405774737500000000 : Int) * 495563324844616411499 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P04AtanMagnitude) = q11EdgeS004G004082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P04AtanIndex_exact : atIdx q11EdgeS004G004082P04AtanReduced = q11EdgeS004G004082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P04AtanReduced = N3.frac (200405774737500000000) (495563324844616411499) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (495563324844616411499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495563324844616411498 rfl
  have hInt12 : (1 : Int) * 495563324844616411499 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1107682873055383588501 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (495563324844616411499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495563324844616411498 rfl
  have hInt24 : (3 : Int) * 495563324844616411499 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116556223366150765503 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (495563324844616411499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495563324844616411498 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (200405774737500000000 : Int) * 8 < (5 : Int) * 495563324844616411499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874570426323082057494 rfl
  have hBridge37 : q11EdgeS004G004082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G004082P04AtanIndex]
theorem q11EdgeS004G004082P04AtanRatio_exact : (q11EdgeS004G004082P04AtanReduced - (q11EdgeS004G004082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P04AtanReduced * ((q11EdgeS004G004082P04AtanIndex : Rat) / 4)) = q11EdgeS004G004082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P04AtanReduced = N3.frac (200405774737500000000) (495563324844616411499) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G004082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G004082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (991126649689232822998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200405774737500000000 : Int) * 2 - (1 : Int) * 495563324844616411499) * (991126649689232822998 : Int) = (-94751775369616411499 : Int) * 495563324844616411499 * 2 := rfl
  have hBridge16 : (q11EdgeS004G004082P04AtanReduced - ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-94751775369616411499) (991126649689232822998) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200405774737500000000 : Int) * (1 : Int) * (495563324844616411499 : Int) = (100202887368750000000 : Int) * 495563324844616411499 * 2 := rfl
  have hBridge22 : (q11EdgeS004G004082P04AtanReduced * ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (100202887368750000000) (495563324844616411499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 495563324844616411499 + (100202887368750000000 : Int) * 1) * (495563324844616411499 : Int) = (595766212213366411499 : Int) * 1 * 495563324844616411499 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P04AtanReduced * ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (595766212213366411499) (495563324844616411499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (991126649689232822998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (495563324844616411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1191532424426732822998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (595766212213366411499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-94751775369616411499 : Int) * 495563324844616411499 * (1191532424426732822998 : Int) = (-94751775369616411499 : Int) * 991126649689232822998 * (595766212213366411499 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P04AtanReduced - ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P04AtanReduced * ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-94751775369616411499) (1191532424426732822998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P04AtanRatio = N3.frac (-94751775369616411499) (1191532424426732822998) := rfl
  have hInt35 : (1191532424426732822998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1191532424426732822998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-94751775369616411499 : Int) * 1191532424426732822998 = (-94751775369616411499 : Int) * 1191532424426732822998 := rfl
  have hBridge38 : ((q11EdgeS004G004082P04AtanReduced - ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P04AtanReduced * ((q11EdgeS004G004082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P04AtanDown_exact : rdn q11EdgeS004G004082P04AtanRatio = q11EdgeS004G004082P04AtanDown := by
  have hBridge1 : q11EdgeS004G004082P04AtanRatio = N3.frac (-94751775369616411499) (1191532424426732822998) := rfl
  have hInt2 : 0 < (1191532424426732822998 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-87434195357 : Int) * 1191532424426732822998 ≤ (-94751775369616411499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213951719261900224062 rfl
  have hInt4 : (-94751775369616411499 : Int) * 1099511627776 < ((-87434195357 : Int)+1) * 1191532424426732822998 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977580705164832598935 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P04AtanRatio) = N3.frac (-87434195357) 1099511627776 := root129_rdn_cert (-87434195357 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87434195357 : Int) * 1099511627776 = (-87434195357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P04AtanRatio) = q11EdgeS004G004082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P04AtanUp_exact : rup q11EdgeS004G004082P04AtanRatio = q11EdgeS004G004082P04AtanUp := by
  have hBridge1 : q11EdgeS004G004082P04AtanRatio = N3.frac (-94751775369616411499) (1191532424426732822998) := rfl
  have hInt2 : 0 < (1191532424426732822998 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-87434195356 : Int)-1) * 1191532424426732822998 < (-94751775369616411499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213951719261900224061 rfl
  have hInt4 : (-94751775369616411499 : Int) * 1099511627776 ≤ (-87434195356 : Int) * 1191532424426732822998 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977580705164832598936 rfl
  have hBridge5 : (rup q11EdgeS004G004082P04AtanRatio) = N3.frac (-87434195356) 1099511627776 := root129_rup_cert (-87434195356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P04AtanUp = N3.frac (-21858548839) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87434195356 : Int) * 274877906944 = (-21858548839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P04AtanRatio) = q11EdgeS004G004082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P04AtanH0 : Rat := ((8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G004082P04AtanH1 : Rat := ((2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G004082P04AtanH2 : Rat := ((1218921541265624703095053895079811138831340495768531541297668068283088385213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G004082P04AtanH3 : Rat := ((143980715966532992504202617138026517230524509686639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G004082P04AtanH4 : Rat := ((13229381369101386558550895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P04AtanP1 : Rat := ((7644738517726040357449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082P04AtanP2 : Rat := ((58442027004404136660500770926910671689787601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082P04AtanP3 : Rat := ((446774014894553702338983686091392028568375040040673791672928189849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082P04AtanP4 : Rat := ((3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082P04AtanP5 : Rat := ((26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082P04AtanP6 : Rat := ((199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082P04AtanH6_exact : hsum (-q11EdgeS004G004082P04AtanDown ^ 2) 6 0 = q11EdgeS004G004082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge8 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (-7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P04AtanH5_exact : hsum (-q11EdgeS004G004082P04AtanDown ^ 2) 5 1 = q11EdgeS004G004082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge8 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (-7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7644738517726040357449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH6)) = q11EdgeS004G004082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P04AtanDown ^ 2) 5 0 q11EdgeS004G004082P04AtanH6 q11EdgeS004G004082P04AtanH5 q11EdgeS004G004082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7038d1af1800d02 : q11EdgeS004G004082P04AtanH4 = N3.frac (13229381369101386558550895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanH4_exact : hsum (-q11EdgeS004G004082P04AtanDown ^ 2) 4 2 = q11EdgeS004G004082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge8 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (-7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P04AtanH4 = N3.frac (13229381369101386558550895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7038d1af1800d02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7644738517726040357449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7644738517726040357449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH5) = N3.frac (-7644738517726040357449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7644738517726040357449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229381369101386558550895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH5)) = N3.frac (13229381369101386558550895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229381369101386558550895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229381369101386558550895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH5)) = q11EdgeS004G004082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P04AtanDown ^ 2) 4 1 q11EdgeS004G004082P04AtanH5 q11EdgeS004G004082P04AtanH4 q11EdgeS004G004082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e39f9cdefa5cb5e9 : q11EdgeS004G004082P04AtanH3 = N3.frac (143980715966532992504202617138026517230524509686639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanH3_exact : hsum (-q11EdgeS004G004082P04AtanDown ^ 2) 3 3 = q11EdgeS004G004082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge8 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (-7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P04AtanH3 = N3.frac (143980715966532992504202617138026517230524509686639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e39f9cdefa5cb5e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P04AtanH4 = N3.frac (13229381369101386558550895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7038d1af1800d02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7644738517726040357449 : Int) * (13229381369101386558550895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-101135161318056628280311614412214530773258866855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH4) = N3.frac (-101135161318056628280311614412214530773258866855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-101135161318056628280311614412214530773258866855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143980715966532992504202617138026517230524509686639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH4)) = N3.frac (143980715966532992504202617138026517230524509686639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143980715966532992504202617138026517230524509686639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143980715966532992504202617138026517230524509686639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH4)) = q11EdgeS004G004082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P04AtanDown ^ 2) 3 2 q11EdgeS004G004082P04AtanH4 q11EdgeS004G004082P04AtanH3 q11EdgeS004G004082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de2c8b4222f5cfea : q11EdgeS004G004082P04AtanH2 = N3.frac (1218921541265624703095053895079811138831340495768531541297668068283088385213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanH2_exact : hsum (-q11EdgeS004G004082P04AtanDown ^ 2) 2 4 = q11EdgeS004G004082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge8 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (-7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P04AtanH2 = N3.frac (1218921541265624703095053895079811138831340495768531541297668068283088385213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de2c8b4222f5cfea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P04AtanH3 = N3.frac (143980715966532992504202617138026517230524509686639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e39f9cdefa5cb5e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7644738517726040357449 : Int) * (143980715966532992504202617138026517230524509686639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1100694925159127461234254587006278527421168953254479336121005842539423911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH3) = N3.frac (-1100694925159127461234254587006278527421168953254479336121005842539423911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1100694925159127461234254587006278527421168953254479336121005842539423911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218921541265624703095053895079811138831340495768531541297668068283088385213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH3)) = N3.frac (1218921541265624703095053895079811138831340495768531541297668068283088385213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218921541265624703095053895079811138831340495768531541297668068283088385213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218921541265624703095053895079811138831340495768531541297668068283088385213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH3)) = q11EdgeS004G004082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P04AtanDown ^ 2) 2 3 q11EdgeS004G004082P04AtanH3 q11EdgeS004G004082P04AtanH2 q11EdgeS004G004082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a7f19bfd5eab817 : q11EdgeS004G004082P04AtanH1 = N3.frac (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanH1_exact : hsum (-q11EdgeS004G004082P04AtanDown ^ 2) 1 5 = q11EdgeS004G004082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge8 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (-7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P04AtanH1 = N3.frac (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a7f19bfd5eab817
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P04AtanH2 = N3.frac (1218921541265624703095053895079811138831340495768531541297668068283088385213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de2c8b4222f5cfea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7644738517726040357449 : Int) * (1218921541265624703095053895079811138831340495768531541297668068283088385213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9318336456599312327340227787198926428717248876364086807959272756094301667759561180042706726001637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH2) = N3.frac (-9318336456599312327340227787198926428717248876364086807959272756094301667759561180042706726001637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9318336456599312327340227787198926428717248876364086807959272756094301667759561180042706726001637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH2)) = N3.frac (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH2)) = q11EdgeS004G004082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P04AtanDown ^ 2) 1 4 q11EdgeS004G004082P04AtanH2 q11EdgeS004G004082P04AtanH1 q11EdgeS004G004082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e35cc28aab146f4b : q11EdgeS004G004082P04AtanH0 = N3.frac (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanH0_exact : hsum (-q11EdgeS004G004082P04AtanDown ^ 2) 0 6 = q11EdgeS004G004082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge8 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (-7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P04AtanH0 = N3.frac (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e35cc28aab146f4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P04AtanH1 = N3.frac (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a7f19bfd5eab817
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7644738517726040357449 : Int) * (2457746690032051832838909842838633765937406474445569862480873784278569481608880274096478503685743643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18788830788101709896394027049820177864848499958527219744988397421540044549979596063644560657006583239758139409529099446707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH1) = N3.frac (-18788830788101709896394027049820177864848499958527219744988397421540044549979596063644560657006583239758139409529099446707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18788830788101709896394027049820177864848499958527219744988397421540044549979596063644560657006583239758139409529099446707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH1)) = N3.frac (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P04AtanDown ^ 2)) * q11EdgeS004G004082P04AtanH1)) = q11EdgeS004G004082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P04AtanDown ^ 2) 0 5 q11EdgeS004G004082P04AtanH1 q11EdgeS004G004082P04AtanH0 q11EdgeS004G004082P04AtanH1_exact hBridge33
theorem q11EdgeS004G004082P04AtanP0_exact : (q11EdgeS004G004082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1cd77a27e7f77f47 : q11EdgeS004G004082P04AtanP1 = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanP1_exact : (q11EdgeS004G004082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P04AtanP1 = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cd77a27e7f77f47
  have hBridge2 : q11EdgeS004G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge10 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7644738517726040357449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04AtanP0 * (q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7644738517726040357449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7644738517726040357449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P04AtanP0 * (q11EdgeS004G004082P04AtanDown ^ 2)) = q11EdgeS004G004082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04AtanDown ^ 2) 0 q11EdgeS004G004082P04AtanP0 q11EdgeS004G004082P04AtanP1 q11EdgeS004G004082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee1bc91e8c02604c : q11EdgeS004G004082P04AtanP2 = N3.frac (58442027004404136660500770926910671689787601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanP2_exact : (q11EdgeS004G004082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P04AtanP2 = N3.frac (58442027004404136660500770926910671689787601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee1bc91e8c02604c
  have hBridge2 : q11EdgeS004G004082P04AtanP1 = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cd77a27e7f77f47
  have hBridge3 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge10 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7644738517726040357449 : Int) * (7644738517726040357449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58442027004404136660500770926910671689787601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04AtanP1 * (q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (58442027004404136660500770926910671689787601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58442027004404136660500770926910671689787601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58442027004404136660500770926910671689787601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P04AtanP1 * (q11EdgeS004G004082P04AtanDown ^ 2)) = q11EdgeS004G004082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04AtanDown ^ 2) 1 q11EdgeS004G004082P04AtanP1 q11EdgeS004G004082P04AtanP2 q11EdgeS004G004082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84eea97597ba1525 : q11EdgeS004G004082P04AtanP3 = N3.frac (446774014894553702338983686091392028568375040040673791672928189849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanP3_exact : (q11EdgeS004G004082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P04AtanP3 = N3.frac (446774014894553702338983686091392028568375040040673791672928189849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84eea97597ba1525
  have hBridge2 : q11EdgeS004G004082P04AtanP2 = N3.frac (58442027004404136660500770926910671689787601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee1bc91e8c02604c
  have hBridge3 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge10 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58442027004404136660500770926910671689787601 : Int) * (7644738517726040357449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (446774014894553702338983686091392028568375040040673791672928189849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04AtanP2 * (q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (446774014894553702338983686091392028568375040040673791672928189849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446774014894553702338983686091392028568375040040673791672928189849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (446774014894553702338983686091392028568375040040673791672928189849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P04AtanP2 * (q11EdgeS004G004082P04AtanDown ^ 2)) = q11EdgeS004G004082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04AtanDown ^ 2) 2 q11EdgeS004G004082P04AtanP2 q11EdgeS004G004082P04AtanP3 q11EdgeS004G004082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e27021ac3fa38f55 : q11EdgeS004G004082P04AtanP4 = N3.frac (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanP4_exact : (q11EdgeS004G004082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P04AtanP4 = N3.frac (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e27021ac3fa38f55
  have hBridge2 : q11EdgeS004G004082P04AtanP3 = N3.frac (446774014894553702338983686091392028568375040040673791672928189849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84eea97597ba1525
  have hBridge3 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge10 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446774014894553702338983686091392028568375040040673791672928189849 : Int) * (7644738517726040357449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04AtanP3 * (q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P04AtanP3 * (q11EdgeS004G004082P04AtanDown ^ 2)) = q11EdgeS004G004082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04AtanDown ^ 2) 3 q11EdgeS004G004082P04AtanP3 q11EdgeS004G004082P04AtanP4 q11EdgeS004G004082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eba4781eb1b7a828 : q11EdgeS004G004082P04AtanP5 = N3.frac (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanP5_exact : (q11EdgeS004G004082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P04AtanP5 = N3.frac (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eba4781eb1b7a828
  have hBridge2 : q11EdgeS004G004082P04AtanP4 = N3.frac (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e27021ac3fa38f55
  have hBridge3 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge10 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3415470520383502347268748195787023885760594914804128415642688486318757656587476493335201 : Int) * (7644738517726040357449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04AtanP4 * (q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P04AtanP4 * (q11EdgeS004G004082P04AtanDown ^ 2)) = q11EdgeS004G004082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04AtanDown ^ 2) 4 q11EdgeS004G004082P04AtanP4 q11EdgeS004G004082P04AtanP5 q11EdgeS004G004082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_82cf5cff1929e3af : q11EdgeS004G004082P04AtanP6 = N3.frac (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanP6_exact : (q11EdgeS004G004082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P04AtanP6 = N3.frac (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82cf5cff1929e3af
  have hBridge2 : q11EdgeS004G004082P04AtanP5 = N3.frac (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eba4781eb1b7a828
  have hBridge3 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87434195357 : Int) * (-87434195357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7644738517726040357449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P04AtanDown ^ 2) = (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanDown) := pow_two q11EdgeS004G004082P04AtanDown
  have hBridge10 : (q11EdgeS004G004082P04AtanDown ^ 2) = N3.frac (7644738517726040357449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26110379043333563443001069167480851097209012443930977282861127077507549788573167883574081899394891400214262249 : Int) * (7644738517726040357449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P04AtanP5 * (q11EdgeS004G004082P04AtanDown ^ 2)) = N3.frac (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P04AtanP5 * (q11EdgeS004G004082P04AtanDown ^ 2)) = q11EdgeS004G004082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P04AtanDown ^ 2) 5 q11EdgeS004G004082P04AtanP5 q11EdgeS004G004082P04AtanP6 q11EdgeS004G004082P04AtanP5_exact hBridge19
def q11EdgeS004G004082P04AtanSeries : QI := ⟨((-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533 : Rat) / (45045 * 2 ^ 520)), ((-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G004082P04AtanShifted : QI := ⟨((5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G004082P04AtanPositive : QI := ⟨((3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G004082P04AtanValue : QI := ⟨((652286740667 : Rat) / 549755813888), ((163071685167 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4c4b63f48d3bba07 : q11EdgeS004G004082P04AtanSeries.lo = N3.frac (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_306448ae15113c37 : q11EdgeS004G004082P04AtanSeries.hi = N3.frac (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanSeries_exact : atser q11EdgeS004G004082P04AtanRatio = q11EdgeS004G004082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P04AtanRatio q11EdgeS004G004082P04AtanDown q11EdgeS004G004082P04AtanUp q11EdgeS004G004082P04AtanH0 q11EdgeS004G004082P04AtanP6 q11EdgeS004G004082P04AtanSeries
    q11EdgeS004G004082P04AtanDown_exact q11EdgeS004G004082P04AtanUp_exact q11EdgeS004G004082P04AtanH0_exact q11EdgeS004G004082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P04AtanDown = N3.frac (-87434195357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P04AtanUp = N3.frac (-21858548839) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082P04AtanH0 = N3.frac (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e35cc28aab146f4b
  have hBridge7 : q11EdgeS004G004082P04AtanP6 = N3.frac (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82cf5cff1929e3af
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-87434195357 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87434195356 rfl
  have hBridge11 : q11EdgeS004G004082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-87434195357 : Int) * (8928706996783036553261365903940615966687582072194732252213246272991803965738375143328076588458671002685646351476040965101133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-780674311842140788541526201925802712558275455086245097486321570255917540800216427033499923578353531969407874754770451047587281984039481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanH0) = N3.frac (-780674311842140788541526201925802712558275455086245097486321570255917540800216427033499923578353531969407874754770451047587281984039481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G004082P04AtanDown) = N3.frac (87434195357) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-87434195357) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (87434195357 : Int) * (199607020384998893465324186599517401638422418607131820164796397948586001711781097168757982705097058518158700476685443811451786642801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17452479214970674603475985636479326016774857625784395397739800192366582515583404858272985056890683534122748749407764118048722187113345811674957 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G004082P04AtanDown) * q11EdgeS004G004082P04AtanP6) = N3.frac (17452479214970674603475985636479326016774857625784395397739800192366582515583404858272985056890683534122748749407764118048722187113345811674957) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17452479214970674603475985636479326016774857625784395397739800192366582515583404858272985056890683534122748749407764118048722187113345811674957 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17452479214970674603475985636479326016774857625784395397739800192366582515583404858272985056890683534122748749407764118048722187113345811674957 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G004082P04AtanDown) * q11EdgeS004G004082P04AtanP6) / (13 : Rat)) = N3.frac (17452479214970674603475985636479326016774857625784395397739800192366582515583404858272985056890683534122748749407764118048722187113345811674957) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-780674311842140788541526201925802712558275455086245097486321570255917540800216427033499923578353531969407874754770451047587281984039481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17452479214970674603475985636479326016774857625784395397739800192366582515583404858272985056890683534122748749407764118048722187113345811674957 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanH0) - (((-q11EdgeS004G004082P04AtanDown) * q11EdgeS004G004082P04AtanP6) / (13 : Rat))) = N3.frac (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-780674311842140788541526201925802712558275455086245097486321570255917540800216427033499923578353531969407874754770451047587281984039481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17452479214970674603475985636479326016774857625784395397739800192366582515583404858272985056890683534122748749407764118048722187113345811674957 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12269105319845946100694844419064427295180405005927430326772260010524131588335728165210527674823890521259206316583730865223165192349876519779572289082899407224523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanH0) + (((-q11EdgeS004G004082P04AtanDown) * q11EdgeS004G004082P04AtanP6) / (13 : Rat))) = N3.frac (-12269105319845946100694844419064427295180405005927430326772260010524131588335728165210527674823890521259206316583730865223165192349876519779572289082899407224523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-21858548839 : Int) * 1099511627776 - (-87434195357 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G004082P04AtanUp - q11EdgeS004G004082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12269105319845946100694844419064427295180405005927430326772260010524131588335728165210527674823890521259206316583730865223165192349876519779572289082899407224523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanH0) + (((-q11EdgeS004G004082P04AtanDown) * q11EdgeS004G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P04AtanUp - q11EdgeS004G004082P04AtanDown)) = N3.frac (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G004082P04AtanSeries.lo = N3.frac (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c4b63f48d3bba07
  have hBridge53 : q11EdgeS004G004082P04AtanSeries.hi = N3.frac (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_306448ae15113c37
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanH0) - (((-q11EdgeS004G004082P04AtanDown) * q11EdgeS004G004082P04AtanP6) / (13 : Rat))) = q11EdgeS004G004082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G004082P04AtanDown * q11EdgeS004G004082P04AtanH0) + (((-q11EdgeS004G004082P04AtanDown) * q11EdgeS004G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P04AtanUp - q11EdgeS004G004082P04AtanDown)) = q11EdgeS004G004082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4c68d9597cff936e : q11EdgeS004G004082P04AtanShifted.lo = N3.frac (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fa9b7b02955ddb9 : q11EdgeS004G004082P04AtanShifted.hi = N3.frac (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanShifted_exact : atanS q11EdgeS004G004082P04AtanReduced = q11EdgeS004G004082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P04AtanReduced q11EdgeS004G004082P04AtanRatio q11EdgeS004G004082P04AtanIndex q11EdgeS004G004082P04AtanSeries q11EdgeS004G004082P04AtanShifted
    q11EdgeS004G004082P04AtanIndex_exact q11EdgeS004G004082P04AtanRatio_exact q11EdgeS004G004082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P04AtanSeries.lo = N3.frac (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c4b63f48d3bba07
  have hBridge9 : q11EdgeS004G004082P04AtanSeries.hi = N3.frac (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_306448ae15113c37
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12269105319846067046375804165839429383760865807656726576535606696384237925151061265627360667819558353045650569020622335871998588155214597424328984569374314676533 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G004082P04AtanSeries.lo) = N3.frac (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12269105319705326937245860549001843247964371829684984723435916385033680863089403295235391332465571332846711320742836461110801431021551065715098748271277566246603 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G004082P04AtanSeries.hi) = N3.frac (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P04AtanShifted.lo = N3.frac (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c68d9597cff936e
  have hBridge21 : q11EdgeS004G004082P04AtanShifted.hi = N3.frac (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fa9b7b02955ddb9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G004082P04AtanSeries.lo) = q11EdgeS004G004082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G004082P04AtanSeries.hi) = q11EdgeS004G004082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b1232beefeb86d32 : q11EdgeS004G004082P04AtanPositive.lo = N3.frac (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5138bc07c58c277a : q11EdgeS004G004082P04AtanPositive.hi = N3.frac (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P04AtanPositive_exact : atanP q11EdgeS004G004082P04AtanMagnitude = q11EdgeS004G004082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P04AtanMagnitude q11EdgeS004G004082P04AtanReduced q11EdgeS004G004082P04AtanShifted q11EdgeS004G004082P04AtanPositive
    q11EdgeS004G004082P04AtanReduced_exact q11EdgeS004G004082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P04AtanMagnitude = N3.frac (495563324844616411499) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (1 : Int) * 200405774737500000000 < (495563324844616411499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295157550107116411498 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P04AtanShifted.lo = N3.frac (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c68d9597cff936e
  have hBridge24 : q11EdgeS004G004082P04AtanShifted.hi = N3.frac (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fa9b7b02955ddb9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1133281072991151095240263100721836812505221067539724414262029760231812726655222059915770505700669162767928743035168058380763814135783158744245875963096132768003693760843845281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P04AtanShifted.hi) = N3.frac (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5666405364942333453450026515291896827923923536978497585165544960531580774795204311491057677991598384122306145196689187455913214231030455955118834058871665871325813378938975963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P04AtanShifted.lo) = N3.frac (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P04AtanPositive.lo = N3.frac (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1232beefeb86d32
  have hBridge46 : q11EdgeS004G004082P04AtanPositive.hi = N3.frac (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5138bc07c58c277a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P04AtanShifted.hi) = q11EdgeS004G004082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P04AtanShifted.lo) = q11EdgeS004G004082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P04AtanValue_exact : atanI q11EdgeS004G004082P04AtanArgument = q11EdgeS004G004082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P04AtanArgument q11EdgeS004G004082P04AtanMagnitude q11EdgeS004G004082P04AtanPositive q11EdgeS004G004082P04AtanValue
    q11EdgeS004G004082P04AtanMagnitude_exact q11EdgeS004G004082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P04AtanArgument = N3.frac (495563324844616411499) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (495563324844616411499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495563324844616411499 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P04AtanPositive.lo = N3.frac (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1232beefeb86d32
  have hBridge10 : q11EdgeS004G004082P04AtanPositive.hi = N3.frac (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5138bc07c58c277a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1304573481334 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1422369728874750287209009219052105725583787726730810288627277465784684521707608291404841637134527364851370266636267212617183228454581988874486753831868117434081172486331826176 rfl
  have hInt13 : (3498993522700948290754330624851242878880665495246660897315526705102710704181718270605950683839308307529406622164402560501282028956163260337174878432626856060693290185585357151 : Int) * 1099511627776 < ((1304573481334 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1526627869778883923485873378819878350648185092549386780218219727733122415473363015089496389041879690325863547094251655355020597967606161727256916673400720965918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P04AtanPositive.lo) = N3.frac (1304573481334) 1099511627776 := root129_rdn_cert (1304573481334 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1304573481336 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7124530815483270679574680009371394589112018432576196103457794226422191407590256137613389560893063767247328962841178708437469538711709462360500574955090875005000089241839992831 rfl
  have hInt17 : (17494967613518163476596667052539842484272881341900228574628036686623041306110634770955493443137813250026729131455574083333746846571964611151290033580297982037202698115838757157 : Int) * 1099511627776 ≤ (1304573481336 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7620457177784900373899732979988525792047845663824789240769691741166843278314600394858300569988971508638840105811415631423549593399231290648217777571253316994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G004082P04AtanPositive.hi) = N3.frac (1304573481336) 1099511627776 := root129_rup_cert (1304573481336 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P04AtanValue.lo = N3.frac (652286740667) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G004082P04AtanValue.hi = N3.frac (163071685167) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1304573481334 : Int) * 549755813888 = (652286740667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P04AtanPositive.lo) = q11EdgeS004G004082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1304573481336 : Int) * 137438953472 = (163071685167 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P04AtanPositive.hi) = q11EdgeS004G004082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P04 : EV := ⟨⟨((-23789471883 : Rat) / 274877906944), ((-95157887527 : Rat) / 1099511627776)⟩, ⟨((253615069813 : Rat) / 549755813888), ((126807534907 : Rat) / 274877906944)⟩, ⟨((652286740667 : Rat) / 549755813888), ((163071685167 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G004082P04AtU_exact : edge q11EdgeS004G004082P04U q11EdgeS004G004082Y = q11EdgeS004G004082P04 := by
  refine q11Edge082_exact q11EdgeS004G004082P04U q11EdgeS004G004082Y q11EdgeS004G004082P04LogArgument q11EdgeS004G004082P04AtanArgument q11EdgeS004G004082P04LogValue q11EdgeS004G004082P04AtanValue q11EdgeS004G004082P04
    q11EdgeS004G004082P04LogArgument_exact q11EdgeS004G004082P04AtanArgument_exact q11EdgeS004G004082P04LogValue_exact q11EdgeS004G004082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P04U = N3.frac (495563324844616411499) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (495563324844616411499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495563324844616411499 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P04LogValue.lo = N3.frac (253615069813) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G004082P04LogValue.hi = N3.frac (126807534907) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (253615069813 : Int) * (549755813888 : Int) = (253615069813 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.lo) = N3.frac (253615069813) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (126807534907 : Int) * (274877906944 : Int) = (126807534907 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.hi) = N3.frac (126807534907) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P04AtanValue.lo = N3.frac (652286740667) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G004082P04AtanValue.hi = N3.frac (163071685167) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((253615069813 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-296140744075 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.lo) - (1 : Rat)) = N3.frac (-296140744075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (73374988869425528567339417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (495563324844616411499 : Int) * (-296140744075 : Int) * (73374988869425528567339417600 : Int) = (-58121382873570549647235741037 : Int) * 337007526277920005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.lo) - (1 : Rat))) = N3.frac (-58121382873570549647235741037) (73374988869425528567339417600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (652286740667 : Int) * (1157949043095621622703325184 : Int) = (817012685089805515624453125 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.lo) = N3.frac (817012685089805515624453125) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73374988869425528567339417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7410873875811978385301281177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-58121382873570549647235741037 : Int) * 1157949043095621622703325184 + (817012685089805515624453125 : Int) * 73374988869425528567339417600) * (7410873875811978385301281177600 : Int) = (-641378485655870214374309844737 : Int) * 73374988869425528567339417600 * 1157949043095621622703325184 := rfl
  have hBridge57 : ((q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.lo)) = N3.frac (-641378485655870214374309844737) (7410873875811978385301281177600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((126807534907 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-148070372037 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.hi) - (1 : Rat)) = N3.frac (-148070372037) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (495563324844616411499 : Int) * (-148070372037 : Int) * (92635923447649729816266014720000 : Int) = (-73378245877635037267212814853463 : Int) * 337007526277920005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.hi) - (1 : Rat))) = N3.frac (-73378245877635037267212814853463) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (289487260773905405675831296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (163071685167 : Int) * (289487260773905405675831296 : Int) = (204253171272764512929140625 : Int) * 67401505255584001 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.hi) = N3.frac (204253171272764512929140625) (289487260773905405675831296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289487260773905405675831296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-73378245877635037267212814853463 : Int) * 289487260773905405675831296 + (204253171272764512929140625 : Int) * 92635923447649729816266014720000) * (92635923447649729816266014720000 : Int) = (-8017231070350393129887814853463 : Int) * 92635923447649729816266014720000 * 289487260773905405675831296 := rfl
  have hBridge77 : ((q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.hi)) = N3.frac (-8017231070350393129887814853463) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7410873875811978385301281177600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-95157887532 : Int) * 7410873875811978385301281177600 ≤ (-641378485655870214374309844737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4361447990422785490208621068288 rfl
  have hInt80 : (-641378485655870214374309844737 : Int) * 1099511627776 < ((-95157887532 : Int)+1) * 7410873875811978385301281177600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3049425885389192895092660109311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.lo))) = N3.frac (-95157887532) 1099511627776 := root129_rdn_cert (-95157887532 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92635923447649729816266014720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-95157887527 : Int)-1) * 92635923447649729816266014720000 < (-8017231070350393129887814853463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66587464871350827855738371571711 rfl
  have hInt84 : (-8017231070350393129887814853463 : Int) * 1099511627776 ≤ (-95157887527 : Int) * 92635923447649729816266014720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26048458576298901960527643148288 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.hi))) = N3.frac (-95157887527) 1099511627776 := root129_rup_cert (-95157887527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P04.g.lo = N3.frac (-23789471883) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-95157887532 : Int) * 274877906944 = (-23789471883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.lo))) = q11EdgeS004G004082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P04.g.hi = N3.frac (-95157887527) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-95157887527 : Int) * 1099511627776 = (-95157887527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P04AtanValue.hi))) = q11EdgeS004G004082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P04.l.lo = N3.frac (253615069813) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (253615069813 : Int) * 549755813888 = (253615069813 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.lo) = q11EdgeS004G004082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P04.l.hi = N3.frac (126807534907) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (126807534907 : Int) * 274877906944 = (126807534907 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P04LogValue.hi) = q11EdgeS004G004082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P04.a.lo = N3.frac (652286740667) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (652286740667 : Int) * 549755813888 = (652286740667 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G004082P04AtanValue.lo = q11EdgeS004G004082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P04.a.hi = N3.frac (163071685167) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (163071685167 : Int) * 137438953472 = (163071685167 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G004082P04AtanValue.hi = q11EdgeS004G004082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P04_exact : edge (q11EdgeS004G004082X - pinnedEdge 4) q11EdgeS004G004082Y = q11EdgeS004G004082P04 := by
  rw [q11EdgeS004G004082P04U_exact]
  exact q11EdgeS004G004082P04AtU_exact

end Li2Lean.P0.Q11Data
end
