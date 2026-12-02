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
def q11EdgeS004G004082F01U : Rat := ((1253830258969936422749 : Rat) / 337007526277920005000)
def q11EdgeS004G004082F01LogArgument : Rat := ((1612252792856755428492634392659126844717001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082F01AtanArgument : Rat := ((1253830258969936422749 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082F01U_exact : q11EdgeS004G004082X + frequencyEdge 1 = q11EdgeS004G004082F01U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 2 + (3 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (1253830258969936422749 : Int) * 337007526277920005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G004082X + frequencyEdge 1) = N3.frac (1253830258969936422749) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082F01U = N3.frac (1253830258969936422749) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1253830258969936422749 : Int) * 337007526277920005000 = (1253830258969936422749 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X + frequencyEdge 1) = q11EdgeS004G004082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082F01LogArgument_exact : q11EdgeS004G004082F01U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082F01LogArgument := by
  have hBridge1 : q11EdgeS004G004082F01U = N3.frac (1253830258969936422749) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253830258969936422749 : Int) * (1253830258969936422749 : Int) * (113574072767962942699154789179200025000000 : Int) = (1572090318308617835298728142659126844717001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082F01U * q11EdgeS004G004082F01U) = N3.frac (1572090318308617835298728142659126844717001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01U ^ 2) = (q11EdgeS004G004082F01U * q11EdgeS004G004082F01U) := pow_two q11EdgeS004G004082F01U
  have hBridge8 : (q11EdgeS004G004082F01U ^ 2) = N3.frac (1572090318308617835298728142659126844717001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1572090318308617835298728142659126844717001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (1612252792856755428492634392659126844717001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082F01U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (1612252792856755428492634392659126844717001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082F01LogArgument = N3.frac (1612252792856755428492634392659126844717001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612252792856755428492634392659126844717001 : Int) * 113574072767962942699154789179200025000000 = (1612252792856755428492634392659126844717001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082F01U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082F01AtanArgument_exact : q11EdgeS004G004082F01U / q11EdgeS004G004082Y = q11EdgeS004G004082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G004082F01U = N3.frac (1253830258969936422749) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1253830258969936422749 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (1253830258969936422749 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082F01U / q11EdgeS004G004082Y) = N3.frac (1253830258969936422749) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082F01AtanArgument = N3.frac (1253830258969936422749) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1253830258969936422749 : Int) * 200405774737500000000 = (1253830258969936422749 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082F01U / q11EdgeS004G004082Y) = q11EdgeS004G004082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082F01LogK : Int := 4
def q11EdgeS004G004082F01LogDown : Rat := ((975514618707 : Rat) / 1099511627776)
def q11EdgeS004G004082F01LogUp : Rat := ((243878654677 : Rat) / 274877906944)
def q11EdgeS004G004082F01LogY : Rat := ((-123997009069 : Rat) / 2075026246483)
theorem q11EdgeS004G004082F01LogK_exact : logRed q11EdgeS004G004082F01LogArgument = q11EdgeS004G004082F01LogK := by
  have hBridge1 : q11EdgeS004G004082F01LogArgument = N3.frac (1612252792856755428492634392659126844717001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13006467640703427397581094057201155716999 : Int) * 1612252792856755428492634392659126844717001 + (184634690540394775584488082357454111946856 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082F01LogArgument.num = (1612252792856755428492634392659126844717001 : Int) ∧ q11EdgeS004G004082F01LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (-13006467640703427397581094057201155716999) (184634690540394775584488082357454111946856) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612252792856755428492634392659126844717001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612252792856755428492634392659126844717001 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612252792856755428492634392659126844717001 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1612252792856755428492634392659126844717001 : Int) * 1 * (1817185164287407083186476626867200400000000 : Int) = (1612252792856755428492634392659126844717001 : Int) * 113574072767962942699154789179200025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082F01LogArgument / pow2z (4 : Int)) = N3.frac (1612252792856755428492634392659126844717001) (1817185164287407083186476626867200400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1817185164287407083186476626867200400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1817185164287407083186476626867200399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612252792856755428492634392659126844717001 : Int) * 3 ≤ (4 : Int) * 1817185164287407083186476626867200400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2431982278579362047268003329491421065848997 rfl
  have hBridge42 : (q11EdgeS004G004082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1817185164287407083186476626867200400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1817185164287407083186476626867200399999999 rfl
  have hInt45 : (2 : Int) * 1817185164287407083186476626867200400000000 ≤ (1612252792856755428492634392659126844717001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1202388049995452119104949924242979734151003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G004082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612252792856755428492634392659126844717001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G004082F01LogDown_exact : rdn (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK) = q11EdgeS004G004082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogArgument = N3.frac (1612252792856755428492634392659126844717001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1817185164287407083186476626867200400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612252792856755428492634392659126844717001 : Int) * 1 * (1817185164287407083186476626867200400000000 : Int) = (1612252792856755428492634392659126844717001 : Int) * 113574072767962942699154789179200025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK) = N3.frac (1612252792856755428492634392659126844717001) (1817185164287407083186476626867200400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1817185164287407083186476626867200400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (975514618707 : Int) * 1817185164287407083186476626867200400000000 ≤ (1612252792856755428492634392659126844717001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486232263514033861953192007090672771019776 rfl
  have hInt18 : (1612252792856755428492634392659126844717001 : Int) * 1099511627776 < ((975514618707 : Int)+1) * 1817185164287407083186476626867200400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1330952900773373221233284619776527628980223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK)) = N3.frac (975514618707) 1099511627776 := root129_rdn_cert (975514618707 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F01LogDown = N3.frac (975514618707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (975514618707 : Int) * 1099511627776 = (975514618707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK)) = q11EdgeS004G004082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F01LogUp_exact : rup (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK) = q11EdgeS004G004082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogArgument = N3.frac (1612252792856755428492634392659126844717001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1817185164287407083186476626867200400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612252792856755428492634392659126844717001 : Int) * 1 * (1817185164287407083186476626867200400000000 : Int) = (1612252792856755428492634392659126844717001 : Int) * 113574072767962942699154789179200025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK) = N3.frac (1612252792856755428492634392659126844717001) (1817185164287407083186476626867200400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1817185164287407083186476626867200400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((975514618708 : Int)-1) * 1817185164287407083186476626867200400000000 < (1612252792856755428492634392659126844717001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486232263514033861953192007090672771019775 rfl
  have hInt18 : (1612252792856755428492634392659126844717001 : Int) * 1099511627776 ≤ (975514618708 : Int) * 1817185164287407083186476626867200400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1330952900773373221233284619776527628980224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK)) = N3.frac (975514618708) 1099511627776 := root129_rup_cert (975514618708 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F01LogUp = N3.frac (243878654677) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (975514618708 : Int) * 274877906944 = (243878654677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082F01LogArgument / pow2z q11EdgeS004G004082F01LogK)) = q11EdgeS004G004082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F01LogY_exact : logCoordinate q11EdgeS004G004082F01LogDown = q11EdgeS004G004082F01LogY := by
  have hBridge1 : q11EdgeS004G004082F01LogDown = N3.frac (975514618707) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((975514618707 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-123997009069 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082F01LogDown - (1 : Rat)) = N3.frac (-123997009069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((975514618707 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2075026246483 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082F01LogDown + (1 : Rat)) = N3.frac (2075026246483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-123997009069 : Int) * 1099511627776 * (2075026246483 : Int) = (-123997009069 : Int) * 1099511627776 * (2075026246483 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082F01LogDown - (1 : Rat)) / (q11EdgeS004G004082F01LogDown + (1 : Rat))) = N3.frac (-123997009069) (2075026246483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082F01LogDown = ((q11EdgeS004G004082F01LogDown - (1 : Rat)) / (q11EdgeS004G004082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082F01LogDown = N3.frac (-123997009069) (2075026246483) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt23 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-123997009069 : Int) * 2075026246483 = (-123997009069 : Int) * 2075026246483 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082F01LogDown = q11EdgeS004G004082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082F01LogH0 : Rat := ((5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972 : Rat) / 5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785)
def q11EdgeS004G004082F01LogH1 : Rat := ((397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267 : Rat) / 1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065)
def q11EdgeS004G004082F01LogH2 : Rat := ((55460552537339404486911345591550910217387476001118890460589333175733496912992 : Rat) / 276595305715194659599922532370334039085019182403219792318815264824294937531585)
def q11EdgeS004G004082F01LogH3 : Rat := ((1840507546939207617307617551283656202852151378592735 : Rat) / 12847765822202198905386895038428769505519060138306053)
def q11EdgeS004G004082F01LogH4 : Rat := ((47501450483849125582783028 : Rat) / 426267658435739459117059611)
def q11EdgeS004G004082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F01LogP1 : Rat := ((15375258258057668246761 : Rat) / 4305733923593327869869289)
def q11EdgeS004G004082F01LogP2 : Rat := ((236398566501970522938476219631360487586991121 : Rat) / 18539344620782393802867092407545121941585945365521)
def q11EdgeS004G004082F01LogP3 : Rat := ((3634689011802417146949367226533261310001823455580239099419344009081 : Rat) / 79825485054890233650771293613372017051953587995157227220437305865597384569)
def q11EdgeS004G004082F01LogP4 : Rat := ((55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641 : Rat) / 343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441)
def q11EdgeS004G004082F01LogP5 : Rat := ((859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801 : Rat) / 1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449)
def q11EdgeS004G004082F01LogP6 : Rat := ((13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561 : Rat) / 6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761)
theorem q11EdgeS004G004082F01LogH6_exact : hsum (q11EdgeS004G004082F01LogY ^ 2) 6 0 = q11EdgeS004G004082F01LogH6 := by
  have hBridge1 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt2 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge6 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge8 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082F01LogH5_exact : hsum (q11EdgeS004G004082F01LogY ^ 2) 5 1 = q11EdgeS004G004082F01LogH5 := by
  have hBridge1 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt2 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge6 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge8 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15375258258057668246761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4305733923593327869869289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH6)) = q11EdgeS004G004082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 5 0 q11EdgeS004G004082F01LogH6 q11EdgeS004G004082F01LogH5 q11EdgeS004G004082F01LogH6_exact hBridge32
theorem q11EdgeS004G004082F01LogH4_exact : hsum (q11EdgeS004G004082F01LogY ^ 2) 4 2 = q11EdgeS004G004082F01LogH4 := by
  have hBridge1 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt2 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge6 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge8 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogH4 = N3.frac (47501450483849125582783028) (426267658435739459117059611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47363073159526606568562179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15375258258057668246761 : Int) * (1 : Int) * (47363073159526606568562179 : Int) = (15375258258057668246761 : Int) * 4305733923593327869869289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH5) = N3.frac (15375258258057668246761) (47363073159526606568562179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47363073159526606568562179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426267658435739459117059611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47363073159526606568562179 + (15375258258057668246761 : Int) * 9) * (426267658435739459117059611 : Int) = (47501450483849125582783028 : Int) * 9 * 47363073159526606568562179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH5)) = N3.frac (47501450483849125582783028) (426267658435739459117059611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426267658435739459117059611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426267658435739459117059611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47501450483849125582783028 : Int) * 426267658435739459117059611 = (47501450483849125582783028 : Int) * 426267658435739459117059611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH5)) = q11EdgeS004G004082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 4 1 q11EdgeS004G004082F01LogH5 q11EdgeS004G004082F01LogH4 q11EdgeS004G004082F01LogH5_exact hBridge32
theorem q11EdgeS004G004082F01LogH3_exact : hsum (q11EdgeS004G004082F01LogY ^ 2) 3 3 = q11EdgeS004G004082F01LogH3 := by
  have hBridge1 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt2 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge6 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge8 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogH3 = N3.frac (1840507546939207617307617551283656202852151378592735) (12847765822202198905386895038428769505519060138306053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F01LogH4 = N3.frac (47501450483849125582783028) (426267658435739459117059611) := rfl
  have hInt19 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426267658435739459117059611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1835395117457456986483842148346967072217008591186579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15375258258057668246761 : Int) * (47501450483849125582783028 : Int) * (1835395117457456986483842148346967072217008591186579 : Int) = (730347068821518689110771848098447233591826772308 : Int) * 4305733923593327869869289 * 426267658435739459117059611 := rfl
  have hBridge23 : ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH4) = N3.frac (730347068821518689110771848098447233591826772308) (1835395117457456986483842148346967072217008591186579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1835395117457456986483842148346967072217008591186579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12847765822202198905386895038428769505519060138306053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1835395117457456986483842148346967072217008591186579 + (730347068821518689110771848098447233591826772308 : Int) * 7) * (12847765822202198905386895038428769505519060138306053 : Int) = (1840507546939207617307617551283656202852151378592735 : Int) * 7 * 1835395117457456986483842148346967072217008591186579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH4)) = N3.frac (1840507546939207617307617551283656202852151378592735) (12847765822202198905386895038428769505519060138306053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12847765822202198905386895038428769505519060138306053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12847765822202198905386895038428769505519060138306053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1840507546939207617307617551283656202852151378592735 : Int) * 12847765822202198905386895038428769505519060138306053 = (1840507546939207617307617551283656202852151378592735 : Int) * 12847765822202198905386895038428769505519060138306053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH4)) = q11EdgeS004G004082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 3 2 q11EdgeS004G004082F01LogH4 q11EdgeS004G004082F01LogH3 q11EdgeS004G004082F01LogH4_exact hBridge32
theorem q11EdgeS004G004082F01LogH2_exact : hsum (q11EdgeS004G004082F01LogY ^ 2) 2 4 = q11EdgeS004G004082F01LogH2 := by
  have hBridge1 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt2 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge6 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge8 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogH2 = N3.frac (55460552537339404486911345591550910217387476001118890460589333175733496912992) (276595305715194659599922532370334039085019182403219792318815264824294937531585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F01LogH3 = N3.frac (1840507546939207617307617551283656202852151378592735) (12847765822202198905386895038428769505519060138306053) := rfl
  have hInt19 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12847765822202198905386895038428769505519060138306053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55319061143038931919984506474066807817003836480643958463763052964858987506317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15375258258057668246761 : Int) * (1840507546939207617307617551283656202852151378592735 : Int) * (55319061143038931919984506474066807817003836480643958463763052964858987506317 : Int) = (28298278860094513385367823496820480076727904094986399365256042174901881335 : Int) * 4305733923593327869869289 * 12847765822202198905386895038428769505519060138306053 := rfl
  have hBridge23 : ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH3) = N3.frac (28298278860094513385367823496820480076727904094986399365256042174901881335) (55319061143038931919984506474066807817003836480643958463763052964858987506317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55319061143038931919984506474066807817003836480643958463763052964858987506317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (276595305715194659599922532370334039085019182403219792318815264824294937531585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55319061143038931919984506474066807817003836480643958463763052964858987506317 + (28298278860094513385367823496820480076727904094986399365256042174901881335 : Int) * 5) * (276595305715194659599922532370334039085019182403219792318815264824294937531585 : Int) = (55460552537339404486911345591550910217387476001118890460589333175733496912992 : Int) * 5 * 55319061143038931919984506474066807817003836480643958463763052964858987506317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH3)) = N3.frac (55460552537339404486911345591550910217387476001118890460589333175733496912992) (276595305715194659599922532370334039085019182403219792318815264824294937531585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276595305715194659599922532370334039085019182403219792318815264824294937531585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (276595305715194659599922532370334039085019182403219792318815264824294937531585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55460552537339404486911345591550910217387476001118890460589333175733496912992 : Int) * 276595305715194659599922532370334039085019182403219792318815264824294937531585 = (55460552537339404486911345591550910217387476001118890460589333175733496912992 : Int) * 276595305715194659599922532370334039085019182403219792318815264824294937531585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH3)) = q11EdgeS004G004082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 2 3 q11EdgeS004G004082F01LogH3 q11EdgeS004G004082F01LogH2 q11EdgeS004G004082F01LogH3_exact hBridge32
theorem q11EdgeS004G004082F01LogH1_exact : hsum (q11EdgeS004G004082F01LogY ^ 2) 1 5 = q11EdgeS004G004082F01LogH1 := by
  have hBridge1 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt2 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge6 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge8 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogH1 = N3.frac (397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267) (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F01LogH2 = N3.frac (55460552537339404486911345591550910217387476001118890460589333175733496912992) (276595305715194659599922532370334039085019182403219792318815264824294937531585) := rfl
  have hInt19 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (276595305715194659599922532370334039085019182403219792318815264824294937531585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15375258258057668246761 : Int) * (55460552537339404486911345591550910217387476001118890460589333175733496912992 : Int) * (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) = (852720318396168845015410612664745021419607472979090494912757058144089608229760398565087854402818912 : Int) * 4305733923593327869869289 * 276595305715194659599922532370334039085019182403219792318815264824294937531585 := rfl
  have hBridge23 : ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH2) = N3.frac (852720318396168845015410612664745021419607472979090494912757058144089608229760398565087854402818912) (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 + (852720318396168845015410612664745021419607472979090494912757058144089608229760398565087854402818912 : Int) * 3) * (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) = (397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267 : Int) * 3 * 1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH2)) = N3.frac (397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267) (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267 : Int) * 1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 = (397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267 : Int) * 1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH2)) = q11EdgeS004G004082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 1 4 q11EdgeS004G004082F01LogH2 q11EdgeS004G004082F01LogH1 q11EdgeS004G004082F01LogH2_exact hBridge32
theorem q11EdgeS004G004082F01LogH0_exact : hsum (q11EdgeS004G004082F01LogY ^ 2) 0 6 = q11EdgeS004G004082F01LogH0 := by
  have hBridge1 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt2 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge6 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge8 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F01LogH0 = N3.frac (5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972) (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F01LogH1 = N3.frac (397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267) (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065) := rfl
  have hInt19 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15375258258057668246761 : Int) * (397834650626589877492903837549155128379854889889452614506159308755295125213166959036866744585822483267 : Int) * (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) = (6116810497387963315104388473000743407075642592024965124217033941187980878332566844310506446058773935896058540593183149448187 : Int) * 4305733923593327869869289 * 1190945790924581125943665280809471150075305847249420572033739655091453106814811595914904970194258993065 := rfl
  have hBridge23 : ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH1) = N3.frac (6116810497387963315104388473000743407075642592024965124217033941187980878332566844310506446058773935896058540593183149448187) (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 + (6116810497387963315104388473000743407075642592024965124217033941187980878332566844310506446058773935896058540593183149448187 : Int) * 1) * (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) = (5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972 : Int) * 1 * 5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH1)) = N3.frac (5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972) (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972 : Int) * 5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 = (5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972 : Int) * 5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F01LogY ^ 2) * q11EdgeS004G004082F01LogH1)) = q11EdgeS004G004082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 0 5 q11EdgeS004G004082F01LogH1 q11EdgeS004G004082F01LogH0 q11EdgeS004G004082F01LogH1_exact hBridge32
theorem q11EdgeS004G004082F01LogP0_exact : (q11EdgeS004G004082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F01LogP0 := by
  have hBridge1 : q11EdgeS004G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082F01LogP1_exact : (q11EdgeS004G004082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F01LogP1 := by
  have hBridge1 : q11EdgeS004G004082F01LogP1 = N3.frac (15375258258057668246761) (4305733923593327869869289) := rfl
  have hBridge2 : q11EdgeS004G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt4 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge8 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge10 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15375258258057668246761 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 1 * 4305733923593327869869289 := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogP0 * (q11EdgeS004G004082F01LogY ^ 2)) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15375258258057668246761 : Int) * 4305733923593327869869289 = (15375258258057668246761 : Int) * 4305733923593327869869289 := rfl
  have hBridge19 : (q11EdgeS004G004082F01LogP0 * (q11EdgeS004G004082F01LogY ^ 2)) = q11EdgeS004G004082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 0 q11EdgeS004G004082F01LogP0 q11EdgeS004G004082F01LogP1 q11EdgeS004G004082F01LogP0_exact hBridge19
theorem q11EdgeS004G004082F01LogP2_exact : (q11EdgeS004G004082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F01LogP2 := by
  have hBridge1 : q11EdgeS004G004082F01LogP2 = N3.frac (236398566501970522938476219631360487586991121) (18539344620782393802867092407545121941585945365521) := rfl
  have hBridge2 : q11EdgeS004G004082F01LogP1 = N3.frac (15375258258057668246761) (4305733923593327869869289) := rfl
  have hBridge3 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt4 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge8 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge10 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge9.trans hBridge8
  have hInt11 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18539344620782393802867092407545121941585945365521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15375258258057668246761 : Int) * (15375258258057668246761 : Int) * (18539344620782393802867092407545121941585945365521 : Int) = (236398566501970522938476219631360487586991121 : Int) * 4305733923593327869869289 * 4305733923593327869869289 := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogP1 * (q11EdgeS004G004082F01LogY ^ 2)) = N3.frac (236398566501970522938476219631360487586991121) (18539344620782393802867092407545121941585945365521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18539344620782393802867092407545121941585945365521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18539344620782393802867092407545121941585945365521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236398566501970522938476219631360487586991121 : Int) * 18539344620782393802867092407545121941585945365521 = (236398566501970522938476219631360487586991121 : Int) * 18539344620782393802867092407545121941585945365521 := rfl
  have hBridge19 : (q11EdgeS004G004082F01LogP1 * (q11EdgeS004G004082F01LogY ^ 2)) = q11EdgeS004G004082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 1 q11EdgeS004G004082F01LogP1 q11EdgeS004G004082F01LogP2 q11EdgeS004G004082F01LogP1_exact hBridge19
theorem q11EdgeS004G004082F01LogP3_exact : (q11EdgeS004G004082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F01LogP3 := by
  have hBridge1 : q11EdgeS004G004082F01LogP3 = N3.frac (3634689011802417146949367226533261310001823455580239099419344009081) (79825485054890233650771293613372017051953587995157227220437305865597384569) := rfl
  have hBridge2 : q11EdgeS004G004082F01LogP2 = N3.frac (236398566501970522938476219631360487586991121) (18539344620782393802867092407545121941585945365521) := rfl
  have hBridge3 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt4 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge8 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge10 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge9.trans hBridge8
  have hInt11 : (18539344620782393802867092407545121941585945365521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79825485054890233650771293613372017051953587995157227220437305865597384569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236398566501970522938476219631360487586991121 : Int) * (15375258258057668246761 : Int) * (79825485054890233650771293613372017051953587995157227220437305865597384569 : Int) = (3634689011802417146949367226533261310001823455580239099419344009081 : Int) * 18539344620782393802867092407545121941585945365521 * 4305733923593327869869289 := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogP2 * (q11EdgeS004G004082F01LogY ^ 2)) = N3.frac (3634689011802417146949367226533261310001823455580239099419344009081) (79825485054890233650771293613372017051953587995157227220437305865597384569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79825485054890233650771293613372017051953587995157227220437305865597384569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79825485054890233650771293613372017051953587995157227220437305865597384569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3634689011802417146949367226533261310001823455580239099419344009081 : Int) * 79825485054890233650771293613372017051953587995157227220437305865597384569 = (3634689011802417146949367226533261310001823455580239099419344009081 : Int) * 79825485054890233650771293613372017051953587995157227220437305865597384569 := rfl
  have hBridge19 : (q11EdgeS004G004082F01LogP2 * (q11EdgeS004G004082F01LogY ^ 2)) = q11EdgeS004G004082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 2 q11EdgeS004G004082F01LogP2 q11EdgeS004G004082F01LogP3 q11EdgeS004G004082F01LogP2_exact hBridge19
theorem q11EdgeS004G004082F01LogP4_exact : (q11EdgeS004G004082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F01LogP4 := by
  have hBridge1 : q11EdgeS004G004082F01LogP4 = N3.frac (55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641) (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441) := rfl
  have hBridge2 : q11EdgeS004G004082F01LogP3 = N3.frac (3634689011802417146949367226533261310001823455580239099419344009081) (79825485054890233650771293613372017051953587995157227220437305865597384569) := rfl
  have hBridge3 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt4 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge8 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge10 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge9.trans hBridge8
  have hInt11 : (79825485054890233650771293613372017051953587995157227220437305865597384569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3634689011802417146949367226533261310001823455580239099419344009081 : Int) * (15375258258057668246761 : Int) * (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 : Int) = (55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641 : Int) * 79825485054890233650771293613372017051953587995157227220437305865597384569 * 4305733923593327869869289 := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogP3 * (q11EdgeS004G004082F01LogY ^ 2)) = N3.frac (55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641) (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641 : Int) * 343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 = (55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641 : Int) * 343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 := rfl
  have hBridge19 : (q11EdgeS004G004082F01LogP3 * (q11EdgeS004G004082F01LogY ^ 2)) = q11EdgeS004G004082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 3 q11EdgeS004G004082F01LogP3 q11EdgeS004G004082F01LogP4 q11EdgeS004G004082F01LogP3_exact hBridge19
theorem q11EdgeS004G004082F01LogP5_exact : (q11EdgeS004G004082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F01LogP5 := by
  have hBridge1 : q11EdgeS004G004082F01LogP5 = N3.frac (859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801) (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449) := rfl
  have hBridge2 : q11EdgeS004G004082F01LogP4 = N3.frac (55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641) (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441) := rfl
  have hBridge3 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt4 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge8 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge10 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge9.trans hBridge8
  have hInt11 : (343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55884282244186579845826174991036616375869960380267446667358110931386167383030430132836641 : Int) * (15375258258057668246761 : Int) * (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 : Int) = (859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801 : Int) * 343707298968133081080422880464493838405571673087855864944802209261602628229382855963897538295601441 * 4305733923593327869869289 := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogP4 * (q11EdgeS004G004082F01LogY ^ 2)) = N3.frac (859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801) (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801 : Int) * 1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 = (859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801 : Int) * 1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 := rfl
  have hBridge19 : (q11EdgeS004G004082F01LogP4 * (q11EdgeS004G004082F01LogY ^ 2)) = q11EdgeS004G004082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 4 q11EdgeS004G004082F01LogP4 q11EdgeS004G004082F01LogP5 q11EdgeS004G004082F01LogP4_exact hBridge19
theorem q11EdgeS004G004082F01LogP6_exact : (q11EdgeS004G004082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F01LogP6 := by
  have hBridge1 : q11EdgeS004G004082F01LogP6 = N3.frac (13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561) (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761) := rfl
  have hBridge2 : q11EdgeS004G004082F01LogP5 = N3.frac (859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801) (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449) := rfl
  have hBridge3 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hInt4 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge8 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge10 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge9.trans hBridge8
  have hInt11 : (1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (859235272070555232845834386407762545108768506827190042022128930650663856068054859005615249949103771422090369801 : Int) * (15375258258057668246761 : Int) * (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 : Int) = (13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561 : Int) * 1479912176953724622741775561719906080251509769663154739841064559196747652142892106897324754140647987010658665229304310045449 * 4305733923593327869869289 := rfl
  have hBridge15 : (q11EdgeS004G004082F01LogP5 * (q11EdgeS004G004082F01LogY ^ 2)) = N3.frac (13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561) (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561 : Int) * 6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 = (13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561 : Int) * 6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 := rfl
  have hBridge19 : (q11EdgeS004G004082F01LogP5 * (q11EdgeS004G004082F01LogY ^ 2)) = q11EdgeS004G004082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01LogY ^ 2) 5 q11EdgeS004G004082F01LogP5 q11EdgeS004G004082F01LogP6 q11EdgeS004G004082F01LogP5_exact hBridge19
def q11EdgeS004G004082F01LogPositive : QI := ⟨((2916930112323 : Rat) / 1099511627776), ((2916930112325 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082F01LogPositive_exact : logPos q11EdgeS004G004082F01LogArgument q11EdgeS004G004082F01LogK = q11EdgeS004G004082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082F01LogArgument q11EdgeS004G004082F01LogK q11EdgeS004G004082F01LogDown q11EdgeS004G004082F01LogUp q11EdgeS004G004082F01LogY q11EdgeS004G004082F01LogH0 q11EdgeS004G004082F01LogP6 q11EdgeS004G004082F01LogPositive
    q11EdgeS004G004082F01LogDown_exact q11EdgeS004G004082F01LogUp_exact q11EdgeS004G004082F01LogY_exact q11EdgeS004G004082F01LogH0_exact q11EdgeS004G004082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F01LogDown = N3.frac (975514618707) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082F01LogUp = N3.frac (243878654677) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082F01LogY = N3.frac (-123997009069) (2075026246483) := rfl
  have hBridge7 : q11EdgeS004G004082F01LogH0 = N3.frac (5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972) (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785) := rfl
  have hBridge8 : q11EdgeS004G004082F01LogP6 = N3.frac (13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561) (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (975514618707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975514618706 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2075026246483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075026246482 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-123997009069 : Int) * 1 < (0 : Int) * 2075026246483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123997009068 rfl
  have hBridge16 : q11EdgeS004G004082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082F01LogY) = N3.frac (123997009069) (2075026246483) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-123997009069) (2075026246483))
  have hInt18 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-123997009069 : Int) * (5134012503642043781115356709832475311478556994474856138673505731557918595553453717243540779543404048927828333560132617456928972 : Int) * (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 : Int) = (-636602194974461898256655936884267442668125231442932119519569011826010711591605343651319087722714801534035249602930921223649529457972847068 : Int) * 2075026246483 * 5127895693144655817800252321359474568071481351882831173549288697616730614675121150399230273097345274991932275019539434307480785 := rfl
  have hBridge22 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0) = N3.frac (-636602194974461898256655936884267442668125231442932119519569011826010711591605343651319087722714801534035249602930921223649529457972847068) (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-636602194974461898256655936884267442668125231442932119519569011826010711591605343651319087722714801534035249602930921223649529457972847068 : Int) * (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 : Int) = (-1273204389948923796513311873768534885336250462885864239039138023652021423183210687302638175445429603068070499205861842447299058915945694136 : Int) * 1 * 10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) = N3.frac (-1273204389948923796513311873768534885336250462885864239039138023652021423183210687302638175445429603068070499205861842447299058915945694136) (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13222291478741628362706117746305588136807244233995656546270057375486897542647484540483489921203571816362414369507866911917557060518118737607837529893850372718563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123997009069 : Int) * (13210964212517231694153547741086347416652992367622308928372640768254902856787803420463307914969112724575128970886263913990125810464561 : Int) * (13222291478741628362706117746305588136807244233995656546270057375486897542647484540483489921203571816362414369507866911917557060518118737607837529893850372718563 : Int) = (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709 : Int) * 2075026246483 * 6372108064248504048885216023765912789003011172952268358794586426734340351343583993773030498916975185761344512066059675560195414136725262693279315761 := rfl
  have hBridge32 : ((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) = N3.frac (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709) (13222291478741628362706117746305588136807244233995656546270057375486897542647484540483489921203571816362414369507866911917557060518118737607837529893850372718563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2075026246483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-123997009069 : Int) * (-123997009069 : Int) * (4305733923593327869869289 : Int) = (15375258258057668246761 : Int) * 2075026246483 * 2075026246483 := rfl
  have hBridge37 : (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) = N3.frac (15375258258057668246761) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082F01LogY ^ 2) = (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogY) := pow_two q11EdgeS004G004082F01LogY
  have hBridge39 : (q11EdgeS004G004082F01LogY ^ 2) = N3.frac (15375258258057668246761) (4305733923593327869869289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4305733923593327869869289 - (15375258258057668246761 : Int) * 1) * (4305733923593327869869289 : Int) = (4290358665335270201622528 : Int) * 1 * 4305733923593327869869289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2)) = N3.frac (4290358665335270201622528) (4305733923593327869869289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13222291478741628362706117746305588136807244233995656546270057375486897542647484540483489921203571816362414369507866911917557060518118737607837529893850372718563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4305733923593327869869289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13175076265294507594746903044780923039016362392402785757969905034862017583113744311383971958604876599735102981918025571910110577952034645336102831645725898571776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4290358665335270201622528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709 : Int) * 4305733923593327869869289 * (13175076265294507594746903044780923039016362392402785757969905034862017583113744311383971958604876599735102981918025571910110577952034645336102831645725898571776 : Int) = (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709 : Int) * 13222291478741628362706117746305588136807244233995656546270057375486897542647484540483489921203571816362414369507866911917557060518118737607837529893850372718563 * (4290358665335270201622528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))) = N3.frac (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709) (13175076265294507594746903044780923039016362392402785757969905034862017583113744311383971958604876599735102981918025571910110577952034645336102831645725898571776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13175076265294507594746903044780923039016362392402785757969905034862017583113744311383971958604876599735102981918025571910110577952034645336102831645725898571776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709 : Int) * (6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 : Int) = (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709 : Int) * 1 * 13175076265294507594746903044780923039016362392402785757969905034862017583113744311383971958604876599735102981918025571910110577952034645336102831645725898571776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2)))) = N3.frac (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709) (6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G004082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G004082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G004082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((243878654677 : Int) * 1099511627776 - (975514618707 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G004082F01LogUp - q11EdgeS004G004082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (975514618707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (975514618707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (975514618707 : Int) = (1 : Int) * 1099511627776 * (975514618707 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082F01LogUp - q11EdgeS004G004082F01LogDown) / q11EdgeS004G004082F01LogDown) = N3.frac (1) (975514618707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1273204389948923796513311873768534885336250462885864239039138023652021423183210687302638175445429603068070499205861842447299058915945694136 : Int) * 6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 - (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709 : Int) * 10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155) * (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) = (-910417247860047160415398211363507171026283684607602583426032611253694959783492167294320258685247381461537869315793423353914557809075248689817913596524140622299863 : Int) * 10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 * 6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) = N3.frac (-910417247860047160415398211363507171026283684607602583426032611253694959783492167294320258685247381461537869315793423353914557809075248689817913596524140622299863) (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-910417247860047160415398211363507171026283684607602583426032611253694959783492167294320258685247381461537869315793423353914557809075248689817913596524140622299863 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640) * (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 : Int) = (1925002998904904439750462071175941248449990691215920928363416178487517064457998668176866175523642956652944553088088008700058878183409804146347308882595173401495109859455510837977 : Int) * 7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) + ((q11EdgeS004G004082F01LogK : Rat) * L2.lo)) = N3.frac (1925002998904904439750462071175941248449990691215920928363416178487517064457998668176866175523642956652944553088088008700058878183409804146347308882595173401495109859455510837977) (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1273204389948923796513311873768534885336250462885864239039138023652021423183210687302638175445429603068070499205861842447299058915945694136 : Int) * 6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 + (1638120049269733621698731693530008284534805816234051222158142008752782316836831268935778011714164551364025566174828703510561066096625145420103709 : Int) * 10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155) * (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) = (-910417247860043376358084398278841046956071630288465308024597110595371774475451948367168365605016139814330809595679772454856693954770139293755230392438220182732073 : Int) * 10640518152502296716360986312240858000734463625634961694861162479010180115111470037196199710517567380438364676741137777854453009786196329155 * 6587538132647253797373451522390461519508181196201392878984952517431008791556872155691985979302438299867551490959012785955055288976017322668051415822862949285888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) = N3.frac (-910417247860043376358084398278841046956071630288465308024597110595371774475451948367168365605016139814330809595679772454856693954770139293755230392438220182732073) (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975514618707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-910417247860043376358084398278841046956071630288465308024597110595371774475451948367168365605016139814330809595679772454856693954770139293755230392438220182732073 : Int) * 975514618707 + (1 : Int) * 7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640) * (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) = (-910417247852243794068592480632051308401809762838757025954887670985576971427705215986074259287492243273802575930406741384081261658029447884688481603368400224992553 : Int) * 7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 * 975514618707 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) + ((q11EdgeS004G004082F01LogUp - q11EdgeS004G004082F01LogDown) / q11EdgeS004G004082F01LogDown)) = N3.frac (-910417247852243794068592480632051308401809762838757025954887670985576971427705215986074259287492243273802575930406741384081261658029447884688481603368400224992553) (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-910417247852243794068592480632051308401809762838757025954887670985576971427705215986074259287492243273802575930406741384081261658029447884688481603368400224992553 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640) * (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 : Int) = (1925002998905648626760010273395359409381419530689863636349415546906646285750179438282111504428247666997929777679320684911913944868063700466331915380190477931451327390764793791783 : Int) * 7608606543207578135966336508360983055031949281612608775227620157632815154248187339824243806094316236347021972057659767778088858767300007681599385275406706425200640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) + ((q11EdgeS004G004082F01LogUp - q11EdgeS004G004082F01LogDown) / q11EdgeS004G004082F01LogDown)) + ((q11EdgeS004G004082F01LogK : Rat) * L2.hi)) = N3.frac (1925002998905648626760010273395359409381419530689863636349415546906646285750179438282111504428247666997929777679320684911913944868063700466331915380190477931451327390764793791783) (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2916930112323 : Int) * 725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 ≤ (1925002998904904439750462071175941248449990691215920928363416178487517064457998668176866175523642956652944553088088008700058878183409804146347308882595173401495109859455510837977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129379124492831114427129878915115586671902023870148546815594442387186891494039771730430407111590678591640115994218188309203166669981677121476112457808547401875306517701068849152 rfl
  have hInt115 : (1925002998904904439750462071175941248449990691215920928363416178487517064457998668176866175523642956652944553088088008700058878183409804146347308882595173401495109859455510837977 : Int) * 1099511627776 < ((2916930112323 : Int)+1) * 725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596234139896929678874103079722215713589781371669383997818997628920263894548000799465576730768192592849535532891285558465288034613215726565199854308110823862124693482298931150847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) + ((q11EdgeS004G004082F01LogK : Rat) * L2.lo))) = N3.frac (2916930112323) 1099511627776 := root129_rdn_cert (2916930112323 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2916930112325 : Int)-1) * 725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 < (1925002998905648626760010273395359409381419530689863636349415546906646285750179438282111504428247666997929777679320684911913944868063700466331915380190477931451327390764793791783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222008130341167797732774961609435893915569022582216190805700290532732744715529620256851362483498216125648507166232240571545187353795122868639659118476467999693251556305543364607 rfl
  have hInt119 : (1925002998905648626760010273395359409381419530689863636349415546906646285750179438282111504428247666997929777679320684911913944868063700466331915380190477931451327390764793791783 : Int) * 1099511627776 ≤ (2916930112325 : Int) * 725613264389760793301232958637331300261683395539532544634592071307450786042040571196007137879783271441175648885503746774491201283197403686675966765919371264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503605134048592995568457997027895406346114372957316353828891780774718041326510950939155775396285055315527141719271506202946013929402280818036307647442903264306748443694456635392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) + ((q11EdgeS004G004082F01LogUp - q11EdgeS004G004082F01LogDown) / q11EdgeS004G004082F01LogDown)) + ((q11EdgeS004G004082F01LogK : Rat) * L2.hi))) = N3.frac (2916930112325) 1099511627776 := root129_rup_cert (2916930112325 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082F01LogPositive.lo = N3.frac (2916930112323) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G004082F01LogPositive.hi = N3.frac (2916930112325) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2916930112323 : Int) * 1099511627776 = (2916930112323 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) + ((q11EdgeS004G004082F01LogK : Rat) * L2.lo))) = q11EdgeS004G004082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2916930112325 : Int) * 1099511627776 = (2916930112325 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082F01LogY * q11EdgeS004G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F01LogY) * q11EdgeS004G004082F01LogP6) / ((1 : Rat) - (q11EdgeS004G004082F01LogY ^ 2))))) + ((q11EdgeS004G004082F01LogUp - q11EdgeS004G004082F01LogDown) / q11EdgeS004G004082F01LogDown)) + ((q11EdgeS004G004082F01LogK : Rat) * L2.hi))) = q11EdgeS004G004082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082F01LogValue : QI := ⟨((2916930112323 : Rat) / 1099511627776), ((2916930112325 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082F01LogValue_exact : logI q11EdgeS004G004082F01LogArgument = q11EdgeS004G004082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082F01LogArgument q11EdgeS004G004082F01LogK q11EdgeS004G004082F01LogPositive q11EdgeS004G004082F01LogValue q11EdgeS004G004082F01LogK_exact q11EdgeS004G004082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F01LogArgument = N3.frac (1612252792856755428492634392659126844717001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (1612252792856755428492634392659126844717001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612252792856755428492634392659126844717000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F01LogPositive.lo = N3.frac (2916930112323) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G004082F01LogPositive.hi = N3.frac (2916930112325) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082F01LogValue.lo = N3.frac (2916930112323) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G004082F01LogValue.hi = N3.frac (2916930112325) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2916930112323 : Int) * 1099511627776 = (2916930112323 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G004082F01LogPositive.lo = q11EdgeS004G004082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2916930112325 : Int) * 1099511627776 = (2916930112325 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082F01LogPositive.hi = q11EdgeS004G004082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082F01AtanMagnitude : Rat := ((1253830258969936422749 : Rat) / 200405774737500000000)
def q11EdgeS004G004082F01AtanReduced : Rat := ((200405774737500000000 : Rat) / 1253830258969936422749)
def q11EdgeS004G004082F01AtanRatio : Rat := ((-452207160019936422749 : Rat) / 5215726810617245690996)
def q11EdgeS004G004082F01AtanDown : Rat := ((-47664213317 : Rat) / 549755813888)
def q11EdgeS004G004082F01AtanUp : Rat := ((-95328426633 : Rat) / 1099511627776)
def q11EdgeS004G004082F01AtanIndex : Nat := 1
theorem q11EdgeS004G004082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082F01AtanArgument = q11EdgeS004G004082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082F01AtanArgument = N3.frac (1253830258969936422749) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (1253830258969936422749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1253830258969936422749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082F01AtanMagnitude = N3.frac (1253830258969936422749) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253830258969936422749 : Int) * 200405774737500000000 = (1253830258969936422749 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082F01AtanArgument = q11EdgeS004G004082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082F01AtanMagnitude = q11EdgeS004G004082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G004082F01AtanMagnitude = N3.frac (1253830258969936422749) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (1 : Int) * 200405774737500000000 < (1253830258969936422749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1053424484232436422748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200405774737500000000 * (1253830258969936422749 : Int) = (200405774737500000000 : Int) * 1 * (1253830258969936422749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082F01AtanMagnitude) = N3.frac (200405774737500000000) (1253830258969936422749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082F01AtanReduced = N3.frac (200405774737500000000) (1253830258969936422749) := rfl
  have hInt14 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200405774737500000000 : Int) * 1253830258969936422749 = (200405774737500000000 : Int) * 1253830258969936422749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082F01AtanMagnitude) = q11EdgeS004G004082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082F01AtanIndex_exact : atIdx q11EdgeS004G004082F01AtanReduced = q11EdgeS004G004082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G004082F01AtanReduced = N3.frac (200405774737500000000) (1253830258969936422749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1253830258969936422749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253830258969936422748 rfl
  have hInt12 : (1 : Int) * 1253830258969936422749 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349415938930063577251 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1253830258969936422749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253830258969936422748 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (200405774737500000000 : Int) * 8 < (3 : Int) * 1253830258969936422749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2158244579009809268246 rfl
  have hBridge25 : q11EdgeS004G004082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082F01AtanIndex]
theorem q11EdgeS004G004082F01AtanRatio_exact : (q11EdgeS004G004082F01AtanReduced - (q11EdgeS004G004082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082F01AtanReduced * ((q11EdgeS004G004082F01AtanIndex : Rat) / 4)) = q11EdgeS004G004082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G004082F01AtanReduced = N3.frac (200405774737500000000) (1253830258969936422749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5015321035879745690996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200405774737500000000 : Int) * 4 - (1 : Int) * 1253830258969936422749) * (5015321035879745690996 : Int) = (-452207160019936422749 : Int) * 1253830258969936422749 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082F01AtanReduced - ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-452207160019936422749) (5015321035879745690996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200405774737500000000 : Int) * (1 : Int) * (1253830258969936422749 : Int) = (50101443684375000000 : Int) * 1253830258969936422749 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082F01AtanReduced * ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (50101443684375000000) (1253830258969936422749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1253830258969936422749 + (50101443684375000000 : Int) * 1) * (1253830258969936422749 : Int) = (1303931702654311422749 : Int) * 1 * 1253830258969936422749 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082F01AtanReduced * ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1303931702654311422749) (1253830258969936422749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5015321035879745690996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1253830258969936422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5215726810617245690996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1303931702654311422749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-452207160019936422749 : Int) * 1253830258969936422749 * (5215726810617245690996 : Int) = (-452207160019936422749 : Int) * 5015321035879745690996 * (1303931702654311422749 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082F01AtanReduced - ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F01AtanReduced * ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-452207160019936422749) (5215726810617245690996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082F01AtanRatio = N3.frac (-452207160019936422749) (5215726810617245690996) := rfl
  have hInt35 : (5215726810617245690996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5215726810617245690996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-452207160019936422749 : Int) * 5215726810617245690996 = (-452207160019936422749 : Int) * 5215726810617245690996 := rfl
  have hBridge38 : ((q11EdgeS004G004082F01AtanReduced - ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F01AtanReduced * ((q11EdgeS004G004082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082F01AtanDown_exact : rdn q11EdgeS004G004082F01AtanRatio = q11EdgeS004G004082F01AtanDown := by
  have hBridge1 : q11EdgeS004G004082F01AtanRatio = N3.frac (-452207160019936422749) (5215726810617245690996) := rfl
  have hInt2 : 0 < (5215726810617245690996 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-95328426634 : Int) * 5215726810617245690996 ≤ (-452207160019936422749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3430513320481353711240 rfl
  have hInt4 : (-452207160019936422749 : Int) * 1099511627776 < ((-95328426634 : Int)+1) * 5215726810617245690996 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785213490135891979755 rfl
  have hBridge5 : (rdn q11EdgeS004G004082F01AtanRatio) = N3.frac (-95328426634) 1099511627776 := root129_rdn_cert (-95328426634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95328426634 : Int) * 549755813888 = (-47664213317 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082F01AtanRatio) = q11EdgeS004G004082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082F01AtanUp_exact : rup q11EdgeS004G004082F01AtanRatio = q11EdgeS004G004082F01AtanUp := by
  have hBridge1 : q11EdgeS004G004082F01AtanRatio = N3.frac (-452207160019936422749) (5215726810617245690996) := rfl
  have hInt2 : 0 < (5215726810617245690996 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-95328426633 : Int)-1) * 5215726810617245690996 < (-452207160019936422749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3430513320481353711239 rfl
  have hInt4 : (-452207160019936422749 : Int) * 1099511627776 ≤ (-95328426633 : Int) * 5215726810617245690996 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785213490135891979756 rfl
  have hBridge5 : (rup q11EdgeS004G004082F01AtanRatio) = N3.frac (-95328426633) 1099511627776 := root129_rup_cert (-95328426633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F01AtanUp = N3.frac (-95328426633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95328426633 : Int) * 1099511627776 = (-95328426633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082F01AtanRatio) = q11EdgeS004G004082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082F01AtanH0 : Rat := ((1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G004082F01AtanH1 : Rat := ((1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G004082F01AtanH2 : Rat := ((2718502051351394002490997756615453017746252558870811209558565541208141291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G004082F01AtanH3 : Rat := ((8990495828241284082560793328162435211858523855055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G004082F01AtanH4 : Rat := ((3304099108860073909159583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G004082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F01AtanP1 : Rat := ((2271877231128480142489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G004082F01AtanP2 : Rat := ((5161426153320009581729296682931993743115121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G004082F01AtanP3 : Rat := ((11726126557878785593057628731072448235266564022122238208810476169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G004082F01AtanP4 : Rat := ((26640319936175791057798771863561241865684886428512418025814450515862778152389058844641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G004082F01AtanP5 : Rat := ((60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G004082F01AtanP6 : Rat := ((137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G004082F01AtanH6_exact : hsum (-q11EdgeS004G004082F01AtanDown ^ 2) 6 0 = q11EdgeS004G004082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge8 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (-2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082F01AtanH5_exact : hsum (-q11EdgeS004G004082F01AtanDown ^ 2) 5 1 = q11EdgeS004G004082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge8 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (-2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2271877231128480142489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH6)) = q11EdgeS004G004082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F01AtanDown ^ 2) 5 0 q11EdgeS004G004082F01AtanH6 q11EdgeS004G004082F01AtanH5 q11EdgeS004G004082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f9c57daba0abb8e : q11EdgeS004G004082F01AtanH4 = N3.frac (3304099108860073909159583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanH4_exact : hsum (-q11EdgeS004G004082F01AtanDown ^ 2) 4 2 = q11EdgeS004G004082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge8 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (-2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F01AtanH4 = N3.frac (3304099108860073909159583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f9c57daba0abb8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2271877231128480142489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2271877231128480142489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH5) = N3.frac (-2271877231128480142489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2271877231128480142489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304099108860073909159583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH5)) = N3.frac (3304099108860073909159583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304099108860073909159583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304099108860073909159583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH5)) = q11EdgeS004G004082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F01AtanDown ^ 2) 4 1 q11EdgeS004G004082F01AtanH5 q11EdgeS004G004082F01AtanH4 q11EdgeS004G004082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_afbcb6d077ae5a66 : q11EdgeS004G004082F01AtanH3 = N3.frac (8990495828241284082560793328162435211858523855055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanH3_exact : hsum (-q11EdgeS004G004082F01AtanDown ^ 2) 3 3 = q11EdgeS004G004082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge8 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (-2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F01AtanH3 = N3.frac (8990495828241284082560793328162435211858523855055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_afbcb6d077ae5a66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F01AtanH4 = N3.frac (3304099108860073909159583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f9c57daba0abb8e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2271877231128480142489 : Int) * (3304099108860073909159583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7506507534811103403500939181366567466079822087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH4) = N3.frac (-7506507534811103403500939181366567466079822087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7506507534811103403500939181366567466079822087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8990495828241284082560793328162435211858523855055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH4)) = N3.frac (8990495828241284082560793328162435211858523855055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8990495828241284082560793328162435211858523855055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8990495828241284082560793328162435211858523855055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH4)) = q11EdgeS004G004082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F01AtanDown ^ 2) 3 2 q11EdgeS004G004082F01AtanH4 q11EdgeS004G004082F01AtanH3 q11EdgeS004G004082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54e338da32a15325 : q11EdgeS004G004082F01AtanH2 = N3.frac (2718502051351394002490997756615453017746252558870811209558565541208141291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanH2_exact : hsum (-q11EdgeS004G004082F01AtanDown ^ 2) 2 4 = q11EdgeS004G004082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge8 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (-2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F01AtanH2 = N3.frac (2718502051351394002490997756615453017746252558870811209558565541208141291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54e338da32a15325
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F01AtanH3 = N3.frac (8990495828241284082560793328162435211858523855055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_afbcb6d077ae5a66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2271877231128480142489 : Int) * (8990495828241284082560793328162435211858523855055 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2917900395533851466633112969249812284877318821732373257158810283275985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH3) = N3.frac (-2917900395533851466633112969249812284877318821732373257158810283275985) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2917900395533851466633112969249812284877318821732373257158810283275985 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2718502051351394002490997756615453017746252558870811209558565541208141291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH3)) = N3.frac (2718502051351394002490997756615453017746252558870811209558565541208141291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2718502051351394002490997756615453017746252558870811209558565541208141291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2718502051351394002490997756615453017746252558870811209558565541208141291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH3)) = q11EdgeS004G004082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F01AtanDown ^ 2) 2 3 q11EdgeS004G004082F01AtanH3 q11EdgeS004G004082F01AtanH2 q11EdgeS004G004082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e8df3d426041a202 : q11EdgeS004G004082F01AtanH1 = N3.frac (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanH1_exact : hsum (-q11EdgeS004G004082F01AtanDown ^ 2) 1 5 = q11EdgeS004G004082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge8 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (-2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F01AtanH1 = N3.frac (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e8df3d426041a202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F01AtanH2 = N3.frac (2718502051351394002490997756615453017746252558870811209558565541208141291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54e338da32a15325
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2271877231128480142489 : Int) * (2718502051351394002490997756615453017746252558870811209558565541208141291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-6176102913241298345283520982175550746477682870173406631905177299239071370378712615274524413299 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH2) = N3.frac (-6176102913241298345283520982175550746477682870173406631905177299239071370378712615274524413299) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-6176102913241298345283520982175550746477682870173406631905177299239071370378712615274524413299 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH2)) = N3.frac (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH2)) = q11EdgeS004G004082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F01AtanDown ^ 2) 1 4 q11EdgeS004G004082F01AtanH2 q11EdgeS004G004082F01AtanH1 q11EdgeS004G004082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6b7d2b65eb40703 : q11EdgeS004G004082F01AtanH0 = N3.frac (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanH0_exact : hsum (-q11EdgeS004G004082F01AtanDown ^ 2) 0 6 = q11EdgeS004G004082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge8 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (-2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F01AtanH0 = N3.frac (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6b7d2b65eb40703
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F01AtanH1 = N3.frac (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e8df3d426041a202
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2271877231128480142489 : Int) * (1370534291332657778198382813072418585618546716305012948998023983992425986261674766891712758182541 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-3113685650959472294040434623082959320300913327839298098300746076496557285883404056640201188397146954428523068352084549 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH1) = N3.frac (-3113685650959472294040434623082959320300913327839298098300746076496557285883404056640201188397146954428523068352084549) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-3113685650959472294040434623082959320300913327839298098300746076496557285883404056640201188397146954428523068352084549 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH1)) = N3.frac (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F01AtanDown ^ 2)) * q11EdgeS004G004082F01AtanH1)) = q11EdgeS004G004082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F01AtanDown ^ 2) 0 5 q11EdgeS004G004082F01AtanH1 q11EdgeS004G004082F01AtanH0 q11EdgeS004G004082F01AtanH1_exact hBridge33
theorem q11EdgeS004G004082F01AtanP0_exact : (q11EdgeS004G004082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1801627c4b1621b1 : q11EdgeS004G004082F01AtanP1 = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanP1_exact : (q11EdgeS004G004082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G004082F01AtanP1 = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1801627c4b1621b1
  have hBridge2 : q11EdgeS004G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge10 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2271877231128480142489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01AtanP0 * (q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2271877231128480142489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2271877231128480142489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F01AtanP0 * (q11EdgeS004G004082F01AtanDown ^ 2)) = q11EdgeS004G004082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01AtanDown ^ 2) 0 q11EdgeS004G004082F01AtanP0 q11EdgeS004G004082F01AtanP1 q11EdgeS004G004082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e9f27de38258776 : q11EdgeS004G004082F01AtanP2 = N3.frac (5161426153320009581729296682931993743115121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanP2_exact : (q11EdgeS004G004082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G004082F01AtanP2 = N3.frac (5161426153320009581729296682931993743115121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e9f27de38258776
  have hBridge2 : q11EdgeS004G004082F01AtanP1 = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1801627c4b1621b1
  have hBridge3 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge10 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2271877231128480142489 : Int) * (2271877231128480142489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5161426153320009581729296682931993743115121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01AtanP1 * (q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (5161426153320009581729296682931993743115121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5161426153320009581729296682931993743115121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5161426153320009581729296682931993743115121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F01AtanP1 * (q11EdgeS004G004082F01AtanDown ^ 2)) = q11EdgeS004G004082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01AtanDown ^ 2) 1 q11EdgeS004G004082F01AtanP1 q11EdgeS004G004082F01AtanP2 q11EdgeS004G004082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f7b07f8bb4b6c77 : q11EdgeS004G004082F01AtanP3 = N3.frac (11726126557878785593057628731072448235266564022122238208810476169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanP3_exact : (q11EdgeS004G004082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G004082F01AtanP3 = N3.frac (11726126557878785593057628731072448235266564022122238208810476169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f7b07f8bb4b6c77
  have hBridge2 : q11EdgeS004G004082F01AtanP2 = N3.frac (5161426153320009581729296682931993743115121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e9f27de38258776
  have hBridge3 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge10 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5161426153320009581729296682931993743115121 : Int) * (2271877231128480142489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11726126557878785593057628731072448235266564022122238208810476169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01AtanP2 * (q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (11726126557878785593057628731072448235266564022122238208810476169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11726126557878785593057628731072448235266564022122238208810476169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11726126557878785593057628731072448235266564022122238208810476169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F01AtanP2 * (q11EdgeS004G004082F01AtanDown ^ 2)) = q11EdgeS004G004082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01AtanDown ^ 2) 2 q11EdgeS004G004082F01AtanP2 q11EdgeS004G004082F01AtanP3 q11EdgeS004G004082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c8dffdca34e106d : q11EdgeS004G004082F01AtanP4 = N3.frac (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanP4_exact : (q11EdgeS004G004082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G004082F01AtanP4 = N3.frac (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3c8dffdca34e106d
  have hBridge2 : q11EdgeS004G004082F01AtanP3 = N3.frac (11726126557878785593057628731072448235266564022122238208810476169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f7b07f8bb4b6c77
  have hBridge3 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge10 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11726126557878785593057628731072448235266564022122238208810476169 : Int) * (2271877231128480142489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01AtanP3 * (q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F01AtanP3 * (q11EdgeS004G004082F01AtanDown ^ 2)) = q11EdgeS004G004082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01AtanDown ^ 2) 3 q11EdgeS004G004082F01AtanP3 q11EdgeS004G004082F01AtanP4 q11EdgeS004G004082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ba1e7fb30ee22e8 : q11EdgeS004G004082F01AtanP5 = N3.frac (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanP5_exact : (q11EdgeS004G004082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G004082F01AtanP5 = N3.frac (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ba1e7fb30ee22e8
  have hBridge2 : q11EdgeS004G004082F01AtanP4 = N3.frac (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3c8dffdca34e106d
  have hBridge3 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge10 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26640319936175791057798771863561241865684886428512418025814450515862778152389058844641 : Int) * (2271877231128480142489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01AtanP4 * (q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F01AtanP4 * (q11EdgeS004G004082F01AtanDown ^ 2)) = q11EdgeS004G004082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01AtanDown ^ 2) 4 q11EdgeS004G004082F01AtanP4 q11EdgeS004G004082F01AtanP5 q11EdgeS004G004082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1a3b635e2f856e5 : q11EdgeS004G004082F01AtanP6 = N3.frac (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanP6_exact : (q11EdgeS004G004082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G004082F01AtanP6 = N3.frac (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1a3b635e2f856e5
  have hBridge2 : q11EdgeS004G004082F01AtanP5 = N3.frac (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ba1e7fb30ee22e8
  have hBridge3 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47664213317 : Int) * (-47664213317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2271877231128480142489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F01AtanDown ^ 2) = (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanDown) := pow_two q11EdgeS004G004082F01AtanDown
  have hBridge10 : (q11EdgeS004G004082F01AtanDown ^ 2) = N3.frac (2271877231128480142489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60523536292975905018978847797446502212453006119639258121510878138027422687370240334449396705195081394051449 : Int) * (2271877231128480142489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F01AtanP5 * (q11EdgeS004G004082F01AtanDown ^ 2)) = N3.frac (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F01AtanP5 * (q11EdgeS004G004082F01AtanDown ^ 2)) = q11EdgeS004G004082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F01AtanDown ^ 2) 5 q11EdgeS004G004082F01AtanP5 q11EdgeS004G004082F01AtanP6 q11EdgeS004G004082F01AtanP5_exact hBridge19
def q11EdgeS004G004082F01AtanSeries : QI := ⟨((-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059 : Rat) / (6435 * 2 ^ 507)), ((-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G004082F01AtanShifted : QI := ⟨((40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221 : Rat) / (613689422607421875 * 2 ^ 507)), ((40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G004082F01AtanPositive : QI := ⟨((363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133 : Rat) / (613689422607421875 * 2 ^ 507)), ((363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G004082F01AtanValue : QI := ⟨((776421287047 : Rat) / 549755813888), ((97052660881 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_60f6610b916d5a21 : q11EdgeS004G004082F01AtanSeries.lo = N3.frac (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e247907f6d8a293 : q11EdgeS004G004082F01AtanSeries.hi = N3.frac (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanSeries_exact : atser q11EdgeS004G004082F01AtanRatio = q11EdgeS004G004082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082F01AtanRatio q11EdgeS004G004082F01AtanDown q11EdgeS004G004082F01AtanUp q11EdgeS004G004082F01AtanH0 q11EdgeS004G004082F01AtanP6 q11EdgeS004G004082F01AtanSeries
    q11EdgeS004G004082F01AtanDown_exact q11EdgeS004G004082F01AtanUp_exact q11EdgeS004G004082F01AtanH0_exact q11EdgeS004G004082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F01AtanDown = N3.frac (-47664213317) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G004082F01AtanUp = N3.frac (-95328426633) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082F01AtanH0 = N3.frac (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6b7d2b65eb40703
  have hBridge7 : q11EdgeS004G004082F01AtanP6 = N3.frac (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1a3b635e2f856e5
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-47664213317 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47664213316 rfl
  have hBridge11 : q11EdgeS004G004082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-47664213317 : Int) * (1245141870650817629150959555749466726024625226760506052342301188970007908435148228112963753766356980546325451664567846331 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-59348707732628993096315533860482135838231332203292257349713011373729184462829908805290880732608701298732075528646334558140059789927 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanH0) = N3.frac (-59348707732628993096315533860482135838231332203292257349713011373729184462829908805290880732608701298732075528646334558140059789927) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G004082F01AtanDown) = N3.frac (47664213317) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-47664213317) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (47664213317 : Int) * (137502044051390176411096374308315340931356079675322708436460036225330144956186558559096169075087358336380777009707401924516916561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6553926759188992278856759070876820737055737635729429675729626706989683507942207746008871953512462438155271597128902985084030643138594042837 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G004082F01AtanDown) * q11EdgeS004G004082F01AtanP6) = N3.frac (6553926759188992278856759070876820737055737635729429675729626706989683507942207746008871953512462438155271597128902985084030643138594042837) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6553926759188992278856759070876820737055737635729429675729626706989683507942207746008871953512462438155271597128902985084030643138594042837 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6553926759188992278856759070876820737055737635729429675729626706989683507942207746008871953512462438155271597128902985084030643138594042837 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G004082F01AtanDown) * q11EdgeS004G004082F01AtanP6) / (13 : Rat)) = N3.frac (6553926759188992278856759070876820737055737635729429675729626706989683507942207746008871953512462438155271597128902985084030643138594042837) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-59348707732628993096315533860482135838231332203292257349713011373729184462829908805290880732608701298732075528646334558140059789927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6553926759188992278856759070876820737055737635729429675729626706989683507942207746008871953512462438155271597128902985084030643138594042837 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanH0) - (((-q11EdgeS004G004082F01AtanDown) * q11EdgeS004G004082F01AtanP6) / (13 : Rat))) = N3.frac (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-59348707732628993096315533860482135838231332203292257349713011373729184462829908805290880732608701298732075528646334558140059789927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6553926759188992278856759070876820737055737635729429675729626706989683507942207746008871953512462438155271597128902985084030643138594042837 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-233181601700893909512254522774485834023012752260815400021533072687306953362904194191387658192414244075123040352938745536349243989695959390022217671604635429 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanH0) + (((-q11EdgeS004G004082F01AtanDown) * q11EdgeS004G004082F01AtanP6) / (13 : Rat))) = N3.frac (-233181601700893909512254522774485834023012752260815400021533072687306953362904194191387658192414244075123040352938745536349243989695959390022217671604635429) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-95328426633 : Int) * 549755813888 - (-47664213317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G004082F01AtanUp - q11EdgeS004G004082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-233181601700893909512254522774485834023012752260815400021533072687306953362904194191387658192414244075123040352938745536349243989695959390022217671604635429 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanH0) + (((-q11EdgeS004G004082F01AtanDown) * q11EdgeS004G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F01AtanUp - q11EdgeS004G004082F01AtanDown)) = N3.frac (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G004082F01AtanSeries.lo = N3.frac (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f6610b916d5a21
  have hBridge53 : q11EdgeS004G004082F01AtanSeries.hi = N3.frac (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e247907f6d8a293
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanH0) - (((-q11EdgeS004G004082F01AtanDown) * q11EdgeS004G004082F01AtanP6) / (13 : Rat))) = q11EdgeS004G004082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G004082F01AtanDown * q11EdgeS004G004082F01AtanH0) + (((-q11EdgeS004G004082F01AtanDown) * q11EdgeS004G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F01AtanUp - q11EdgeS004G004082F01AtanDown)) = q11EdgeS004G004082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_56c51e753de1c30b : q11EdgeS004G004082F01AtanShifted.lo = N3.frac (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea2484f01feda77b : q11EdgeS004G004082F01AtanShifted.hi = N3.frac (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanShifted_exact : atanS q11EdgeS004G004082F01AtanReduced = q11EdgeS004G004082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082F01AtanReduced q11EdgeS004G004082F01AtanRatio q11EdgeS004G004082F01AtanIndex q11EdgeS004G004082F01AtanSeries q11EdgeS004G004082F01AtanShifted
    q11EdgeS004G004082F01AtanIndex_exact q11EdgeS004G004082F01AtanRatio_exact q11EdgeS004G004082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082F01AtanSeries.lo = N3.frac (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f6610b916d5a21
  have hBridge9 : q11EdgeS004G004082F01AtanSeries.hi = N3.frac (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e247907f6d8a293
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-233181601700900397899746119876841902214492920313345085201792444822685925693344113978060520978082792858357017690752519255230401603651192580358924879707044059 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082F01AtanSeries.lo) = N3.frac (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-233181601698441705908582231513628829851416191570203555655316142834306626820522691855046692400730385460228805631941005509278168352692516064400120489482323749 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082F01AtanSeries.hi) = N3.frac (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082F01AtanShifted.lo = N3.frac (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c51e753de1c30b
  have hBridge21 : q11EdgeS004G004082F01AtanShifted.hi = N3.frac (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea2484f01feda77b
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082F01AtanSeries.lo) = q11EdgeS004G004082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082F01AtanSeries.hi) = q11EdgeS004G004082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ad4ae3188e5651aa : q11EdgeS004G004082F01AtanPositive.lo = N3.frac (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_caeaeb427a30d5a7 : q11EdgeS004G004082F01AtanPositive.hi = N3.frac (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F01AtanPositive_exact : atanP q11EdgeS004G004082F01AtanMagnitude = q11EdgeS004G004082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082F01AtanMagnitude q11EdgeS004G004082F01AtanReduced q11EdgeS004G004082F01AtanShifted q11EdgeS004G004082F01AtanPositive
    q11EdgeS004G004082F01AtanReduced_exact q11EdgeS004G004082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F01AtanMagnitude = N3.frac (1253830258969936422749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (1 : Int) * 200405774737500000000 < (1253830258969936422749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1053424484232436422748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082F01AtanShifted.lo = N3.frac (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c51e753de1c30b
  have hBridge24 : q11EdgeS004G004082F01AtanShifted.hi = N3.frac (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea2484f01feda77b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (40753968368515396484717777743234702590669760720568771801550919491170809955871583616662798520823822041963872762237025254279921323946350464320363981942098804978323067286507 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F01AtanShifted.hi) = N3.frac (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (40753968368280917343810839084040055694873780560608268863674036038817446719975986445722334925605391325176466233944797011570158947263777730008635644657233418864170990259221 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F01AtanShifted.lo) = N3.frac (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082F01AtanPositive.lo = N3.frac (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad4ae3188e5651aa
  have hBridge46 : q11EdgeS004G004082F01AtanPositive.hi = N3.frac (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_caeaeb427a30d5a7
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F01AtanShifted.hi) = q11EdgeS004G004082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F01AtanShifted.lo) = q11EdgeS004G004082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082F01AtanValue_exact : atanI q11EdgeS004G004082F01AtanArgument = q11EdgeS004G004082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082F01AtanArgument q11EdgeS004G004082F01AtanMagnitude q11EdgeS004G004082F01AtanPositive q11EdgeS004G004082F01AtanValue
    q11EdgeS004G004082F01AtanMagnitude_exact q11EdgeS004G004082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F01AtanArgument = N3.frac (1253830258969936422749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (1253830258969936422749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1253830258969936422749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F01AtanPositive.lo = N3.frac (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad4ae3188e5651aa
  have hBridge10 : q11EdgeS004G004082F01AtanPositive.hi = N3.frac (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_caeaeb427a30d5a7
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1552842574094 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106082551510396481064093287534699030117980595238083329637186219266292811438343368179739958020420761724702525875357034108761781886387217009348695917617907423147272551006208 rfl
  have hInt13 : (363148322690017264822009493250511782777100761285777603719650641730101113073298018305222768368473878702432695771486696397684176322882124971768917755966225416273855359962133 : Int) * 1099511627776 < ((1552842574094 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151049633082031167050346113088904492153919936576945014116780821184129807944763086418329415076712944955790098787250986605890476974364400474759813299150092576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS004G004082F01AtanPositive.lo) = N3.frac (1552842574094) 1099511627776 := root129_rdn_cert (1552842574094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1552842574096 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106762910229674161227838157042352117268493999815819433067613578166140826183053618269601846867564337509253495725604705748261275267243350430130130890145248891136250147241983 rfl
  have hInt17 : (363148322690251743964202092832668567913468938448856124268887027841529618027963450678415345060607841692210449165264593173796401822877737809653907387554848889808549983073259 : Int) * 1099511627776 ≤ (1552842574096 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150369274362753486886601243581251405003406531999208910686353462284281793200052836328467526229569369171239128937003314966390983593508267053978378326622751108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS004G004082F01AtanPositive.hi) = N3.frac (1552842574096) 1099511627776 := root129_rup_cert (1552842574096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082F01AtanValue.lo = N3.frac (776421287047) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G004082F01AtanValue.hi = N3.frac (97052660881) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1552842574094 : Int) * 549755813888 = (776421287047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082F01AtanPositive.lo) = q11EdgeS004G004082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1552842574096 : Int) * 68719476736 = (97052660881 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082F01AtanPositive.hi) = q11EdgeS004G004082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082F01 : EV := ⟨⟨((1129448498651 : Rat) / 549755813888), ((564724249327 : Rat) / 274877906944)⟩, ⟨((2916930112323 : Rat) / 2199023255552), ((2916930112325 : Rat) / 2199023255552)⟩, ⟨((776421287047 : Rat) / 549755813888), ((97052660881 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G004082F01AtU_exact : edge q11EdgeS004G004082F01U q11EdgeS004G004082Y = q11EdgeS004G004082F01 := by
  refine q11Edge082_exact q11EdgeS004G004082F01U q11EdgeS004G004082Y q11EdgeS004G004082F01LogArgument q11EdgeS004G004082F01AtanArgument q11EdgeS004G004082F01LogValue q11EdgeS004G004082F01AtanValue q11EdgeS004G004082F01
    q11EdgeS004G004082F01LogArgument_exact q11EdgeS004G004082F01AtanArgument_exact q11EdgeS004G004082F01LogValue_exact q11EdgeS004G004082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F01U = N3.frac (1253830258969936422749) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (1253830258969936422749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1253830258969936422749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082F01LogValue.lo = N3.frac (2916930112323) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G004082F01LogValue.hi = N3.frac (2916930112325) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2916930112323 : Int) * (2199023255552 : Int) = (2916930112323 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.lo) = N3.frac (2916930112323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2916930112325 : Int) * (2199023255552 : Int) = (2916930112325 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.hi) = N3.frac (2916930112325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082F01AtanValue.lo = N3.frac (776421287047) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G004082F01AtanValue.hi = N3.frac (97052660881) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2916930112323 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (717906856771 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.lo) - (1 : Rat)) = N3.frac (717906856771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1253830258969936422749 : Int) * (717906856771 : Int) * (741087387581197838530128117760000 : Int) = (900133340141475985441442449083479 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.lo) - (1 : Rat))) = N3.frac (900133340141475985441442449083479) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (776421287047 : Int) * (1157949043095621622703325184 : Int) = (972495684708380678594765625 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.lo) = N3.frac (972495684708380678594765625) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((900133340141475985441442449083479 : Int) * 1157949043095621622703325184 + (972495684708380678594765625 : Int) * 741087387581197838530128117760000) * (741087387581197838530128117760000 : Int) = (1522530578354839619742092449083479 : Int) * 741087387581197838530128117760000 * 1157949043095621622703325184 := rfl
  have hBridge57 : ((q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.lo)) = N3.frac (1522530578354839619742092449083479) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2916930112325 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (717906856773 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.hi) - (1 : Rat)) = N3.frac (717906856773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1253830258969936422749 : Int) * (717906856773 : Int) * (741087387581197838530128117760000 : Int) = (900133340143983645959382321928977 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.hi) - (1 : Rat))) = N3.frac (900133340143983645959382321928977) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (144743630386952702837915648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (97052660881 : Int) * (144743630386952702837915648 : Int) = (121561960588704151835859375 : Int) * 67401505255584001 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.hi) = N3.frac (121561960588704151835859375) (144743630386952702837915648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (144743630386952702837915648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((900133340143983645959382321928977 : Int) * 144743630386952702837915648 + (121561960588704151835859375 : Int) * 741087387581197838530128117760000) * (741087387581197838530128117760000 : Int) = (1522530578358148903358982321928977 : Int) * 741087387581197838530128117760000 * 144743630386952702837915648 := rfl
  have hBridge77 : ((q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.hi)) = N3.frac (1522530578358148903358982321928977) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (741087387581197838530128117760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2258896997302 : Int) * 741087387581197838530128117760000 ≤ (1522530578354839619742092449083479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113140261925887526629336315592704 rfl
  have hInt80 : (1522530578354839619742092449083479 : Int) * 1099511627776 < ((2258896997302 : Int)+1) * 741087387581197838530128117760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627947125655310311900791802167295 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.lo))) = N3.frac (2258896997302) 1099511627776 := root129_rdn_cert (2258896997302 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (741087387581197838530128117760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2258896997308 : Int)-1) * 741087387581197838530128117760000 < (1522530578358148903358982321928977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46299140398931192861862660145151 rfl
  have hInt84 : (1522530578358148903358982321928977 : Int) * 1099511627776 ≤ (2258896997308 : Int) * 741087387581197838530128117760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694788247182266645668265457614848 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.hi))) = N3.frac (2258896997308) 1099511627776 := root129_rup_cert (2258896997308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082F01.g.lo = N3.frac (1129448498651) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2258896997302 : Int) * 549755813888 = (1129448498651 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.lo))) = q11EdgeS004G004082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082F01.g.hi = N3.frac (564724249327) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2258896997308 : Int) * 274877906944 = (564724249327 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F01AtanValue.hi))) = q11EdgeS004G004082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082F01.l.lo = N3.frac (2916930112323) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2916930112323 : Int) * 2199023255552 = (2916930112323 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.lo) = q11EdgeS004G004082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082F01.l.hi = N3.frac (2916930112325) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2916930112325 : Int) * 2199023255552 = (2916930112325 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F01LogValue.hi) = q11EdgeS004G004082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082F01.a.lo = N3.frac (776421287047) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (776421287047 : Int) * 549755813888 = (776421287047 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G004082F01AtanValue.lo = q11EdgeS004G004082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082F01.a.hi = N3.frac (97052660881) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (97052660881 : Int) * 68719476736 = (97052660881 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G004082F01AtanValue.hi = q11EdgeS004G004082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082F01_exact : edge (q11EdgeS004G004082X + frequencyEdge 1) q11EdgeS004G004082Y = q11EdgeS004G004082F01 := by
  rw [q11EdgeS004G004082F01U_exact]
  exact q11EdgeS004G004082F01AtU_exact

end Li2Lean.P0.Q11Data
end
