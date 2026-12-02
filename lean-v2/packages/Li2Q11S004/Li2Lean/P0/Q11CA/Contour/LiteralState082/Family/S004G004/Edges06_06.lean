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
def q11EdgeS004G004082P06U : Rat := ((411311443275136410249 : Rat) / 337007526277920005000)
def q11EdgeS004G004082P06LogArgument : Rat := ((209339577917213350112318652858706032242001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082P06AtanArgument : Rat := ((137103814425045470083 : Rat) / 66801924912500000000)
theorem q11EdgeS004G004082P06U_exact : q11EdgeS004G004082X - pinnedEdge 6 = q11EdgeS004G004082P06U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (32 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (411311443275136410249 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 6) = N3.frac (411311443275136410249) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P06U = N3.frac (411311443275136410249) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (411311443275136410249 : Int) * 337007526277920005000 = (411311443275136410249 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 6) = q11EdgeS004G004082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P06LogArgument_exact : q11EdgeS004G004082P06U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P06LogArgument := by
  have hBridge1 : q11EdgeS004G004082P06U = N3.frac (411311443275136410249) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (411311443275136410249 : Int) * (411311443275136410249 : Int) * (113574072767962942699154789179200025000000 : Int) = (169177103369075756918412402858706032242001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082P06U * q11EdgeS004G004082P06U) = N3.frac (169177103369075756918412402858706032242001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06U ^ 2) = (q11EdgeS004G004082P06U * q11EdgeS004G004082P06U) := pow_two q11EdgeS004G004082P06U
  have hBridge8 : (q11EdgeS004G004082P06U ^ 2) = N3.frac (169177103369075756918412402858706032242001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((169177103369075756918412402858706032242001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (209339577917213350112318652858706032242001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P06U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (209339577917213350112318652858706032242001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P06LogArgument = N3.frac (209339577917213350112318652858706032242001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209339577917213350112318652858706032242001 : Int) * 113574072767962942699154789179200025000000 = (209339577917213350112318652858706032242001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082P06U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P06AtanArgument_exact : q11EdgeS004G004082P06U / q11EdgeS004G004082Y = q11EdgeS004G004082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P06U = N3.frac (411311443275136410249) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (411311443275136410249 : Int) * 67401505255584001 * (66801924912500000000 : Int) = (137103814425045470083 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P06U / q11EdgeS004G004082Y) = N3.frac (137103814425045470083) (66801924912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P06AtanArgument = N3.frac (137103814425045470083) (66801924912500000000) := rfl
  have hInt10 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (137103814425045470083 : Int) * 66801924912500000000 = (137103814425045470083 : Int) * 66801924912500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P06U / q11EdgeS004G004082Y) = q11EdgeS004G004082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P06LogK : Int := 1
def q11EdgeS004G004082P06LogDown : Rat := ((1013309175519 : Rat) / 1099511627776)
def q11EdgeS004G004082P06LogUp : Rat := ((31665911735 : Rat) / 34359738368)
def q11EdgeS004G004082P06LogY : Rat := ((-86202452257 : Rat) / 2112820803295)
theorem q11EdgeS004G004082P06LogK_exact : logRed q11EdgeS004G004082P06LogArgument = q11EdgeS004G004082P06LogK := by
  have hBridge1 : q11EdgeS004G004082P06LogArgument = N3.frac (209339577917213350112318652858706032242001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (49858652162480040671222418217559631758001 : Int) * 209339577917213350112318652858706032242001 + (-91899400495558478613255699865747287144284 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P06LogArgument.num = (209339577917213350112318652858706032242001 : Int) ∧ q11EdgeS004G004082P06LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (49858652162480040671222418217559631758001) (-91899400495558478613255699865747287144284) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 209339577917213350112318652858706032242001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (209339577917213350112318652858706032242001 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 209339577917213350112318652858706032242001 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (209339577917213350112318652858706032242001 : Int) * 1 * (227148145535925885398309578358400050000000 : Int) = (209339577917213350112318652858706032242001 : Int) * 113574072767962942699154789179200025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P06LogArgument / pow2z (1 : Int)) = N3.frac (209339577917213350112318652858706032242001) (227148145535925885398309578358400050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (209339577917213350112318652858706032242001 : Int) * 3 ≤ (4 : Int) * 227148145535925885398309578358400050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280573848392063491256282354857482103273997 rfl
  have hBridge42 : (q11EdgeS004G004082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (227148145535925885398309578358400050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227148145535925885398309578358400049999999 rfl
  have hInt45 : (2 : Int) * 227148145535925885398309578358400050000000 ≤ (209339577917213350112318652858706032242001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173722442679788279540336801859317996726003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 209339577917213350112318652858706032242001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G004082P06LogDown_exact : rdn (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK) = q11EdgeS004G004082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogArgument = N3.frac (209339577917213350112318652858706032242001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227148145535925885398309578358400050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209339577917213350112318652858706032242001 : Int) * 1 * (227148145535925885398309578358400050000000 : Int) = (209339577917213350112318652858706032242001 : Int) * 113574072767962942699154789179200025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK) = N3.frac (209339577917213350112318652858706032242001) (227148145535925885398309578358400050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (227148145535925885398309578358400050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1013309175519 : Int) * 227148145535925885398309578358400050000000 ≤ (209339577917213350112318652858706032242001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17155024622514671612465090004482315419776 rfl
  have hInt18 : (209339577917213350112318652858706032242001 : Int) * 1099511627776 < ((1013309175519 : Int)+1) * 227148145535925885398309578358400050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209993120913411213785844488353917734580223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK)) = N3.frac (1013309175519) 1099511627776 := root129_rdn_cert (1013309175519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P06LogDown = N3.frac (1013309175519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1013309175519 : Int) * 1099511627776 = (1013309175519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK)) = q11EdgeS004G004082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P06LogUp_exact : rup (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK) = q11EdgeS004G004082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogArgument = N3.frac (209339577917213350112318652858706032242001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227148145535925885398309578358400050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209339577917213350112318652858706032242001 : Int) * 1 * (227148145535925885398309578358400050000000 : Int) = (209339577917213350112318652858706032242001 : Int) * 113574072767962942699154789179200025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK) = N3.frac (209339577917213350112318652858706032242001) (227148145535925885398309578358400050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (227148145535925885398309578358400050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1013309175520 : Int)-1) * 227148145535925885398309578358400050000000 < (209339577917213350112318652858706032242001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17155024622514671612465090004482315419775 rfl
  have hInt18 : (209339577917213350112318652858706032242001 : Int) * 1099511627776 ≤ (1013309175520 : Int) * 227148145535925885398309578358400050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209993120913411213785844488353917734580224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK)) = N3.frac (1013309175520) 1099511627776 := root129_rup_cert (1013309175520 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P06LogUp = N3.frac (31665911735) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1013309175520 : Int) * 34359738368 = (31665911735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P06LogArgument / pow2z q11EdgeS004G004082P06LogK)) = q11EdgeS004G004082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P06LogY_exact : logCoordinate q11EdgeS004G004082P06LogDown = q11EdgeS004G004082P06LogY := by
  have hBridge1 : q11EdgeS004G004082P06LogDown = N3.frac (1013309175519) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1013309175519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-86202452257 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P06LogDown - (1 : Rat)) = N3.frac (-86202452257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1013309175519 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2112820803295 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P06LogDown + (1 : Rat)) = N3.frac (2112820803295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86202452257 : Int) * 1099511627776 * (2112820803295 : Int) = (-86202452257 : Int) * 1099511627776 * (2112820803295 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P06LogDown - (1 : Rat)) / (q11EdgeS004G004082P06LogDown + (1 : Rat))) = N3.frac (-86202452257) (2112820803295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P06LogDown = ((q11EdgeS004G004082P06LogDown - (1 : Rat)) / (q11EdgeS004G004082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P06LogDown = N3.frac (-86202452257) (2112820803295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt23 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86202452257 : Int) * 2112820803295 = (-86202452257 : Int) * 2112820803295 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P06LogDown = q11EdgeS004G004082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P06LogH0 : Rat := ((1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612 : Rat) / 1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125)
def q11EdgeS004G004082P06LogH1 : Rat := ((91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663 : Rat) / 275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125)
def q11EdgeS004G004082P06LogH2 : Rat := ((12344001317045916980818011897747762882152157430091206401356991966623112761312 : Rat) / 61646613054565605226593453463581609279714387975398389066311820249873100203125)
def q11EdgeS004G004082P06LogH3 : Rat := ((1975370367750892996672855192769706371130690973924463 : Rat) / 13809688806992427387278194545658426435971458152483125)
def q11EdgeS004G004082P06LogH4 : Rat := ((49171006980173503190973716 : Rat) / 441937162936776779202845475)
def q11EdgeS004G004082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P06LogP1 : Rat := ((7430862775120364394049 : Rat) / 4464011746836129082857025)
def q11EdgeS004G004082P06LogP2 : Rat := ((55217721582669523215362778839304782946614401 : Rat) / 19927400875890948610791045520430629777736591850625)
def q11EdgeS004G004082P06LogP3 : Rat := ((410315311835619292787101987819184497480153484413619486092422099649 : Rat) / 88956151593889762231736585084533346723974585823085698508386465007031890625)
def q11EdgeS004G004082P06LogP4 : Rat := ((3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801 : Rat) / 397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625)
def q11EdgeS004G004082P06LogP5 : Rat := ((22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249 : Rat) / 1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625)
def q11EdgeS004G004082P06LogP6 : Rat := ((168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201 : Rat) / 7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625)
theorem q11EdgeS004G004082P06LogH6_exact : hsum (q11EdgeS004G004082P06LogY ^ 2) 6 0 = q11EdgeS004G004082P06LogH6 := by
  have hBridge1 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt2 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge6 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge8 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P06LogH5_exact : hsum (q11EdgeS004G004082P06LogY ^ 2) 5 1 = q11EdgeS004G004082P06LogH5 := by
  have hBridge1 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt2 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge6 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge8 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7430862775120364394049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4464011746836129082857025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH6)) = q11EdgeS004G004082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 5 0 q11EdgeS004G004082P06LogH6 q11EdgeS004G004082P06LogH5 q11EdgeS004G004082P06LogH6_exact hBridge32
theorem q11EdgeS004G004082P06LogH4_exact : hsum (q11EdgeS004G004082P06LogY ^ 2) 4 2 = q11EdgeS004G004082P06LogH4 := by
  have hBridge1 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt2 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge6 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge8 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogH4 = N3.frac (49171006980173503190973716) (441937162936776779202845475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49104129215197419911427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7430862775120364394049 : Int) * (1 : Int) * (49104129215197419911427275 : Int) = (7430862775120364394049 : Int) * 4464011746836129082857025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH5) = N3.frac (7430862775120364394049) (49104129215197419911427275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49104129215197419911427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (441937162936776779202845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49104129215197419911427275 + (7430862775120364394049 : Int) * 9) * (441937162936776779202845475 : Int) = (49171006980173503190973716 : Int) * 9 * 49104129215197419911427275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH5)) = N3.frac (49171006980173503190973716) (441937162936776779202845475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (441937162936776779202845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (441937162936776779202845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49171006980173503190973716 : Int) * 441937162936776779202845475 = (49171006980173503190973716 : Int) * 441937162936776779202845475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH5)) = q11EdgeS004G004082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 4 1 q11EdgeS004G004082P06LogH5 q11EdgeS004G004082P06LogH4 q11EdgeS004G004082P06LogH5_exact hBridge32
theorem q11EdgeS004G004082P06LogH3_exact : hsum (q11EdgeS004G004082P06LogY ^ 2) 3 3 = q11EdgeS004G004082P06LogH3 := by
  have hBridge1 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt2 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge6 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge8 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogH3 = N3.frac (1975370367750892996672855192769706371130690973924463) (13809688806992427387278194545658426435971458152483125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P06LogH4 = N3.frac (49171006980173503190973716) (441937162936776779202845475) := rfl
  have hInt19 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (441937162936776779202845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1972812686713203912468313506522632347995922593211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7430862775120364394049 : Int) * (49171006980173503190973716 : Int) * (1972812686713203912468313506522632347995922593211875 : Int) = (365383005384154886363098035296289019252625816084 : Int) * 4464011746836129082857025 * 441937162936776779202845475 := rfl
  have hBridge23 : ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH4) = N3.frac (365383005384154886363098035296289019252625816084) (1972812686713203912468313506522632347995922593211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1972812686713203912468313506522632347995922593211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13809688806992427387278194545658426435971458152483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1972812686713203912468313506522632347995922593211875 + (365383005384154886363098035296289019252625816084 : Int) * 7) * (13809688806992427387278194545658426435971458152483125 : Int) = (1975370367750892996672855192769706371130690973924463 : Int) * 7 * 1972812686713203912468313506522632347995922593211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH4)) = N3.frac (1975370367750892996672855192769706371130690973924463) (13809688806992427387278194545658426435971458152483125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13809688806992427387278194545658426435971458152483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13809688806992427387278194545658426435971458152483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1975370367750892996672855192769706371130690973924463 : Int) * 13809688806992427387278194545658426435971458152483125 = (1975370367750892996672855192769706371130690973924463 : Int) * 13809688806992427387278194545658426435971458152483125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH4)) = q11EdgeS004G004082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 3 2 q11EdgeS004G004082P06LogH4 q11EdgeS004G004082P06LogH3 q11EdgeS004G004082P06LogH4_exact hBridge32
theorem q11EdgeS004G004082P06LogH2_exact : hsum (q11EdgeS004G004082P06LogY ^ 2) 2 4 = q11EdgeS004G004082P06LogH2 := by
  have hBridge1 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt2 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge6 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge8 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogH2 = N3.frac (12344001317045916980818011897747762882152157430091206401356991966623112761312) (61646613054565605226593453463581609279714387975398389066311820249873100203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P06LogH3 = N3.frac (1975370367750892996672855192769706371130690973924463) (13809688806992427387278194545658426435971458152483125) := rfl
  have hInt19 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13809688806992427387278194545658426435971458152483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7430862775120364394049 : Int) * (1975370367750892996672855192769706371130690973924463 : Int) * (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) = (14678706132795935499321205031441026209279835011528588094627916648492720687 : Int) * 4464011746836129082857025 * 13809688806992427387278194545658426435971458152483125 := rfl
  have hBridge23 : ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH3) = N3.frac (14678706132795935499321205031441026209279835011528588094627916648492720687) (61646613054565605226593453463581609279714387975398389066311820249873100203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61646613054565605226593453463581609279714387975398389066311820249873100203125 + (14678706132795935499321205031441026209279835011528588094627916648492720687 : Int) * 5) * (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) = (12344001317045916980818011897747762882152157430091206401356991966623112761312 : Int) * 5 * 61646613054565605226593453463581609279714387975398389066311820249873100203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH3)) = N3.frac (12344001317045916980818011897747762882152157430091206401356991966623112761312) (61646613054565605226593453463581609279714387975398389066311820249873100203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12344001317045916980818011897747762882152157430091206401356991966623112761312 : Int) * 61646613054565605226593453463581609279714387975398389066311820249873100203125 = (12344001317045916980818011897747762882152157430091206401356991966623112761312 : Int) * 61646613054565605226593453463581609279714387975398389066311820249873100203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH3)) = q11EdgeS004G004082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 2 3 q11EdgeS004G004082P06LogH3 q11EdgeS004G004082P06LogH2 q11EdgeS004G004082P06LogH3_exact hBridge32
theorem q11EdgeS004G004082P06LogH1_exact : hsum (q11EdgeS004G004082P06LogY ^ 2) 1 5 = q11EdgeS004G004082P06LogH1 := by
  have hBridge1 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt2 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge6 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge8 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogH1 = N3.frac (91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663) (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P06LogH2 = N3.frac (12344001317045916980818011897747762882152157430091206401356991966623112761312) (61646613054565605226593453463581609279714387975398389066311820249873100203125) := rfl
  have hInt19 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61646613054565605226593453463581609279714387975398389066311820249873100203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7430862775120364394049 : Int) * (12344001317045916980818011897747762882152157430091206401356991966623112761312 : Int) * (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) = (91726579882873255697167243392586677098928460560359988728776362228056455302052752761073518050232288 : Int) * 4464011746836129082857025 * 61646613054565605226593453463581609279714387975398389066311820249873100203125 := rfl
  have hBridge23 : ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH2) = N3.frac (91726579882873255697167243392586677098928460560359988728776362228056455302052752761073518050232288) (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 + (91726579882873255697167243392586677098928460560359988728776362228056455302052752761073518050232288 : Int) * 3) * (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) = (91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663 : Int) * 3 * 275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH2)) = N3.frac (91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663) (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663 : Int) * 275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 = (91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663 : Int) * 275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH2)) = q11EdgeS004G004082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 1 4 q11EdgeS004G004082P06LogH2 q11EdgeS004G004082P06LogH1 q11EdgeS004G004082P06LogH2_exact hBridge32
theorem q11EdgeS004G004082P06LogH0_exact : hsum (q11EdgeS004G004082P06LogY ^ 2) 0 6 = q11EdgeS004G004082P06LogH0 := by
  have hBridge1 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt2 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge6 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge8 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P06LogH0 = N3.frac (1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612) (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P06LogH1 = N3.frac (91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663) (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125) := rfl
  have hInt19 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7430862775120364394049 : Int) * (91822128189296982153586504506095173712186626227605649640229728189889429154307479267837878012327966663 : Int) * (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) = (682317634294177212924719621900933193612026318298544236483962634429692736555475193343929476717100814928851506084248267588487 : Int) * 4464011746836129082857025 * 275191204828242326693668011788107761105263093301135868954502855482984118097016279545230413482833203125 := rfl
  have hBridge23 : ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH1) = N3.frac (682317634294177212924719621900933193612026318298544236483962634429692736555475193343929476717100814928851506084248267588487) (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 + (682317634294177212924719621900933193612026318298544236483962634429692736555475193343929476717100814928851506084248267588487 : Int) * 1) * (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) = (1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612 : Int) * 1 * 1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH1)) = N3.frac (1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612) (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612 : Int) * 1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 = (1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612 : Int) * 1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P06LogY ^ 2) * q11EdgeS004G004082P06LogH1)) = q11EdgeS004G004082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 0 5 q11EdgeS004G004082P06LogH1 q11EdgeS004G004082P06LogH0 q11EdgeS004G004082P06LogH1_exact hBridge32
theorem q11EdgeS004G004082P06LogP0_exact : (q11EdgeS004G004082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P06LogP0 := by
  have hBridge1 : q11EdgeS004G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P06LogP1_exact : (q11EdgeS004G004082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P06LogP1 := by
  have hBridge1 : q11EdgeS004G004082P06LogP1 = N3.frac (7430862775120364394049) (4464011746836129082857025) := rfl
  have hBridge2 : q11EdgeS004G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt4 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge8 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge10 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7430862775120364394049 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 1 * 4464011746836129082857025 := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogP0 * (q11EdgeS004G004082P06LogY ^ 2)) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7430862775120364394049 : Int) * 4464011746836129082857025 = (7430862775120364394049 : Int) * 4464011746836129082857025 := rfl
  have hBridge19 : (q11EdgeS004G004082P06LogP0 * (q11EdgeS004G004082P06LogY ^ 2)) = q11EdgeS004G004082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 0 q11EdgeS004G004082P06LogP0 q11EdgeS004G004082P06LogP1 q11EdgeS004G004082P06LogP0_exact hBridge19
theorem q11EdgeS004G004082P06LogP2_exact : (q11EdgeS004G004082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P06LogP2 := by
  have hBridge1 : q11EdgeS004G004082P06LogP2 = N3.frac (55217721582669523215362778839304782946614401) (19927400875890948610791045520430629777736591850625) := rfl
  have hBridge2 : q11EdgeS004G004082P06LogP1 = N3.frac (7430862775120364394049) (4464011746836129082857025) := rfl
  have hBridge3 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt4 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge8 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge10 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge9.trans hBridge8
  have hInt11 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19927400875890948610791045520430629777736591850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7430862775120364394049 : Int) * (7430862775120364394049 : Int) * (19927400875890948610791045520430629777736591850625 : Int) = (55217721582669523215362778839304782946614401 : Int) * 4464011746836129082857025 * 4464011746836129082857025 := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogP1 * (q11EdgeS004G004082P06LogY ^ 2)) = N3.frac (55217721582669523215362778839304782946614401) (19927400875890948610791045520430629777736591850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19927400875890948610791045520430629777736591850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19927400875890948610791045520430629777736591850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55217721582669523215362778839304782946614401 : Int) * 19927400875890948610791045520430629777736591850625 = (55217721582669523215362778839304782946614401 : Int) * 19927400875890948610791045520430629777736591850625 := rfl
  have hBridge19 : (q11EdgeS004G004082P06LogP1 * (q11EdgeS004G004082P06LogY ^ 2)) = q11EdgeS004G004082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 1 q11EdgeS004G004082P06LogP1 q11EdgeS004G004082P06LogP2 q11EdgeS004G004082P06LogP1_exact hBridge19
theorem q11EdgeS004G004082P06LogP3_exact : (q11EdgeS004G004082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P06LogP3 := by
  have hBridge1 : q11EdgeS004G004082P06LogP3 = N3.frac (410315311835619292787101987819184497480153484413619486092422099649) (88956151593889762231736585084533346723974585823085698508386465007031890625) := rfl
  have hBridge2 : q11EdgeS004G004082P06LogP2 = N3.frac (55217721582669523215362778839304782946614401) (19927400875890948610791045520430629777736591850625) := rfl
  have hBridge3 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt4 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge8 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge10 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge9.trans hBridge8
  have hInt11 : (19927400875890948610791045520430629777736591850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88956151593889762231736585084533346723974585823085698508386465007031890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55217721582669523215362778839304782946614401 : Int) * (7430862775120364394049 : Int) * (88956151593889762231736585084533346723974585823085698508386465007031890625 : Int) = (410315311835619292787101987819184497480153484413619486092422099649 : Int) * 19927400875890948610791045520430629777736591850625 * 4464011746836129082857025 := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogP2 * (q11EdgeS004G004082P06LogY ^ 2)) = N3.frac (410315311835619292787101987819184497480153484413619486092422099649) (88956151593889762231736585084533346723974585823085698508386465007031890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88956151593889762231736585084533346723974585823085698508386465007031890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88956151593889762231736585084533346723974585823085698508386465007031890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (410315311835619292787101987819184497480153484413619486092422099649 : Int) * 88956151593889762231736585084533346723974585823085698508386465007031890625 = (410315311835619292787101987819184497480153484413619486092422099649 : Int) * 88956151593889762231736585084533346723974585823085698508386465007031890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P06LogP2 * (q11EdgeS004G004082P06LogY ^ 2)) = q11EdgeS004G004082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 2 q11EdgeS004G004082P06LogP2 q11EdgeS004G004082P06LogP3 q11EdgeS004G004082P06LogP2_exact hBridge19
theorem q11EdgeS004G004082P06LogP4_exact : (q11EdgeS004G004082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P06LogP4 := by
  have hBridge1 : q11EdgeS004G004082P06LogP4 = N3.frac (3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801) (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625) := rfl
  have hBridge2 : q11EdgeS004G004082P06LogP3 = N3.frac (410315311835619292787101987819184497480153484413619486092422099649) (88956151593889762231736585084533346723974585823085698508386465007031890625) := rfl
  have hBridge3 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt4 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge8 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge10 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge9.trans hBridge8
  have hInt11 : (88956151593889762231736585084533346723974585823085698508386465007031890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (410315311835619292787101987819184497480153484413619486092422099649 : Int) * (7430862775120364394049 : Int) * (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 : Int) = (3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801 : Int) * 88956151593889762231736585084533346723974585823085698508386465007031890625 * 4464011746836129082857025 := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogP3 * (q11EdgeS004G004082P06LogY ^ 2)) = N3.frac (3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801) (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801 : Int) * 397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 = (3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801 : Int) * 397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P06LogP3 * (q11EdgeS004G004082P06LogY ^ 2)) = q11EdgeS004G004082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 3 q11EdgeS004G004082P06LogP3 q11EdgeS004G004082P06LogP4 q11EdgeS004G004082P06LogP3_exact hBridge19
theorem q11EdgeS004G004082P06LogP5_exact : (q11EdgeS004G004082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P06LogP5 := by
  have hBridge1 : q11EdgeS004G004082P06LogP5 = N3.frac (22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249) (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625) := rfl
  have hBridge2 : q11EdgeS004G004082P06LogP4 = N3.frac (3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801) (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625) := rfl
  have hBridge3 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt4 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge8 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge10 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge9.trans hBridge8
  have hInt11 : (397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3048996776781207675721622955485054960308973349632240983773770865395467834809988180588801 : Int) * (7430862775120364394049 : Int) * (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 : Int) = (22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249 : Int) * 397101305668459345878308819319058818333712977346516405417753038214984297398291889675657162312890625 * 4464011746836129082857025 := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogP4 * (q11EdgeS004G004082P06LogY ^ 2)) = N3.frac (22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249) (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249 : Int) * 1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 = (22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249 : Int) * 1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P06LogP4 * (q11EdgeS004G004082P06LogY ^ 2)) = q11EdgeS004G004082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 4 q11EdgeS004G004082P06LogP4 q11EdgeS004G004082P06LogP5 q11EdgeS004G004082P06LogP4_exact hBridge19
theorem q11EdgeS004G004082P06LogP6_exact : (q11EdgeS004G004082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P06LogP6 := by
  have hBridge1 : q11EdgeS004G004082P06LogP6 = N3.frac (168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201) (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625) := rfl
  have hBridge2 : q11EdgeS004G004082P06LogP5 = N3.frac (22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249) (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625) := rfl
  have hBridge3 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hInt4 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge8 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge10 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge9.trans hBridge8
  have hInt11 : (1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22656676650045451086558703457038037809232859703422330789199667448052591158912486198015073189192198016400445249 : Int) * (7430862775120364394049 : Int) * (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 : Int) = (168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201 : Int) * 1772664893187966852234143311769732494417681009421769731149227521889160673490087772652915406394095884833963564578861337890625 * 4464011746836129082857025 := rfl
  have hBridge15 : (q11EdgeS004G004082P06LogP5 * (q11EdgeS004G004082P06LogY ^ 2)) = N3.frac (168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201) (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201 : Int) * 7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 = (168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201 : Int) * 7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P06LogP5 * (q11EdgeS004G004082P06LogY ^ 2)) = q11EdgeS004G004082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06LogY ^ 2) 5 q11EdgeS004G004082P06LogP5 q11EdgeS004G004082P06LogP6 q11EdgeS004G004082P06LogP5_exact hBridge19
def q11EdgeS004G004082P06LogPositive : QI := ⟨((168088516463 : Rat) / 274877906944), ((336177032927 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082P06LogPositive_exact : logPos q11EdgeS004G004082P06LogArgument q11EdgeS004G004082P06LogK = q11EdgeS004G004082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P06LogArgument q11EdgeS004G004082P06LogK q11EdgeS004G004082P06LogDown q11EdgeS004G004082P06LogUp q11EdgeS004G004082P06LogY q11EdgeS004G004082P06LogH0 q11EdgeS004G004082P06LogP6 q11EdgeS004G004082P06LogPositive
    q11EdgeS004G004082P06LogDown_exact q11EdgeS004G004082P06LogUp_exact q11EdgeS004G004082P06LogY_exact q11EdgeS004G004082P06LogH0_exact q11EdgeS004G004082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P06LogDown = N3.frac (1013309175519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P06LogUp = N3.frac (31665911735) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G004082P06LogY = N3.frac (-86202452257) (2112820803295) := rfl
  have hBridge7 : q11EdgeS004G004082P06LogH0 = N3.frac (1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612) (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125) := rfl
  have hBridge8 : q11EdgeS004G004082P06LogP6 = N3.frac (168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201) (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1013309175519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1013309175518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2112820803295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112820803294 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86202452257 : Int) * 1 < (0 : Int) * 2112820803295 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86202452256 rfl
  have hBridge16 : q11EdgeS004G004082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082P06LogY) = N3.frac (86202452257) (2112820803295) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86202452257) (2112820803295))
  have hInt18 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86202452257 : Int) * (1229139088613555205811186034678325551825064965847584967922898635303618039465186301641814306107825549004865601759235155425791612 : Int) * (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 : Int) = (-105954803603422484951972573110903504733903341934399778736124546066810588746361663980888898437119415382176740896352043694427775939861068284 : Int) * 2112820803295 * 1228456770979261028598261315056424618631452939529286423686414672669188346728630826448470376631108448189936750253150907158203125 := rfl
  have hBridge22 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0) = N3.frac (-105954803603422484951972573110903504733903341934399778736124546066810588746361663980888898437119415382176740896352043694427775939861068284) (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-105954803603422484951972573110903504733903341934399778736124546066810588746361663980888898437119415382176740896352043694427775939861068284 : Int) * (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 : Int) = (-211909607206844969903945146221807009467806683868799557472249092133621177492723327961777796874238830764353481792704087388855551879722136568 : Int) * 1 * 2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) = N3.frac (-211909607206844969903945146221807009467806683868799557472249092133621177492723327961777796874238830764353481792704087388855551879722136568) (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16719167044401195834196444403076374561971147455376374504152683662681363894540281052498679840120077687490849550540740026253786676451901639095982728476292724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86202452257 : Int) * (168358655126761501693339220319510273905944473402210802580942039579090499811114063491458322317512996671484412944262165331529685923201 : Int) * (16719167044401195834196444403076374561971147455376374504152683662681363894540281052498679840120077687490849550540740026253786676451901639095982728476292724609375 : Int) = (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657 : Int) * 2112820803295 * 7913196906395096085585962993676807090220840353852397485962384479760567973265508168316418706933156871678893760587166259021623534270228735761962890625 := rfl
  have hBridge32 : ((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) = N3.frac (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657) (16719167044401195834196444403076374561971147455376374504152683662681363894540281052498679840120077687490849550540740026253786676451901639095982728476292724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2112820803295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86202452257 : Int) * (-86202452257 : Int) * (4464011746836129082857025 : Int) = (7430862775120364394049 : Int) * 2112820803295 * 2112820803295 := rfl
  have hBridge37 : (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) = N3.frac (7430862775120364394049) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082P06LogY ^ 2) = (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogY) := pow_two q11EdgeS004G004082P06LogY
  have hBridge39 : (q11EdgeS004G004082P06LogY ^ 2) = N3.frac (7430862775120364394049) (4464011746836129082857025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4464011746836129082857025 - (7430862775120364394049 : Int) * 1) * (4464011746836129082857025 : Int) = (4456580884061008718462976 : Int) * 1 * 4464011746836129082857025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2)) = N3.frac (4456580884061008718462976) (4464011746836129082857025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16719167044401195834196444403076374561971147455376374504152683662681363894540281052498679840120077687490849550540740026253786676451901639095982728476292724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4464011746836129082857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16691336061180931315603676845684664800849556597731004281224061607324248598034673714326824039648561204457596039714756626136710865763024977535404133580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4456580884061008718462976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657 : Int) * 4464011746836129082857025 * (16691336061180931315603676845684664800849556597731004281224061607324248598034673714326824039648561204457596039714756626136710865763024977535404133580800000000000 : Int) = (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657 : Int) * 16719167044401195834196444403076374561971147455376374504152683662681363894540281052498679840120077687490849550540740026253786676451901639095982728476292724609375 * (4456580884061008718462976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))) = N3.frac (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657) (16691336061180931315603676845684664800849556597731004281224061607324248598034673714326824039648561204457596039714756626136710865763024977535404133580800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16691336061180931315603676845684664800849556597731004281224061607324248598034673714326824039648561204457596039714756626136710865763024977535404133580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657 : Int) * (8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 : Int) = (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657 : Int) * 1 * 16691336061180931315603676845684664800849556597731004281224061607324248598034673714326824039648561204457596039714756626136710865763024977535404133580800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2)))) = N3.frac (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657) (8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G004082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G004082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((31665911735 : Int) * 1099511627776 - (1013309175519 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G004082P06LogUp - q11EdgeS004G004082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1013309175519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1013309175519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1013309175519 : Int) = (1 : Int) * 1099511627776 * (1013309175519 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082P06LogUp - q11EdgeS004G004082P06LogDown) / q11EdgeS004G004082P06LogDown) = N3.frac (1) (1013309175519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (42841095890364390376716103903923972988847195267509577655141758125465571401622329200105515035097973758107829835267875340417557888791764109007537276190720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-211909607206844969903945146221807009467806683868799557472249092133621177492723327961777796874238830764353481792704087388855551879722136568 : Int) * 8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 - (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657 : Int) * 2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875) * (42841095890364390376716103903923972988847195267509577655141758125465571401622329200105515035097973758107829835267875340417557888791764109007537276190720000000000 : Int) = (-3497749276395934372244736990433971661542728545258684597474015560773698617770428089421860852138301620700943008108522120607354817704421690812652421716276025513411 : Int) * 2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 * 8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) = N3.frac (-3497749276395934372244736990433971661542728545258684597474015560773698617770428089421860852138301620700943008108522120607354817704421690812652421716276025513411) (42841095890364390376716103903923972988847195267509577655141758125465571401622329200105515035097973758107829835267875340417557888791764109007537276190720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42841095890364390376716103903923972988847195267509577655141758125465571401622329200105515035097973758107829835267875340417557888791764109007537276190720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2091850385271698748863091010933787743596054456421366096442468658469998603594840292973902101323143249907608878675189225606326068788660356885133656064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3497749276395934372244736990433971661542728545258684597474015560773698617770428089421860852138301620700943008108522120607354817704421690812652421716276025513411 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 42841095890364390376716103903923972988847195267509577655141758125465571401622329200105515035097973758107829835267875340417557888791764109007537276190720000000000) * (2091850385271698748863091010933787743596054456421366096442468658469998603594840292973902101323143249907608878675189225606326068788660356885133656064000000000000000000000 : Int) = (1279171657817793099799249207496425641744253271533638565496912848205770969771187993472903032061366046817460054151401626257522951756281097001472083511704270583884916870313 : Int) * 42841095890364390376716103903923972988847195267509577655141758125465571401622329200105515035097973758107829835267875340417557888791764109007537276190720000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) + ((q11EdgeS004G004082P06LogK : Rat) * L2.lo)) = N3.frac (1279171657817793099799249207496425641744253271533638565496912848205770969771187993472903032061366046817460054151401626257522951756281097001472083511704270583884916870313) (2091850385271698748863091010933787743596054456421366096442468658469998603594840292973902101323143249907608878675189225606326068788660356885133656064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-211909607206844969903945146221807009467806683868799557472249092133621177492723327961777796874238830764353481792704087388855551879722136568 : Int) * 8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 + (14512928930617386632745698794498188671998171376947083067733308544900753185449827576103702756880731690550635020147432109082628327572939171114657 : Int) * 2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875) * (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 : Int) = (-52466239145939013348679999541432033480303313826159213474391841361754686835626905426611922222801077590543920561995151464312529162861780563465023879511508031043987 : Int) * 2595509021673584130228466439517838140987520423249256000871268363887389004530838768112356913077749747390923053405104094266852692211279296875 * 8345668030590465657801838422842332400424778298865502140612030803662124299017336857163412019824280602228798019857378313068355432881512488767702066790400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) = N3.frac (-52466239145939013348679999541432033480303313826159213474391841361754686835626905426611922222801077590543920561995151464312529162861780563465023879511508031043987) (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1013309175519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52466239145939013348679999541432033480303313826159213474391841361754686835626905426611922222801077590543920561995151464312529162861780563465023879511508031043987 : Int) * 1013309175519 + (1 : Int) * 642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000) * (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 : Int) = (-52466239145304837271051640485705904079928548211273505393354322708310485868291893120049649606552672223353253191594936660877726900143098485035327964708308031043987 : Int) * 642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 * 1013309175519 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) + ((q11EdgeS004G004082P06LogUp - q11EdgeS004G004082P06LogDown) / q11EdgeS004G004082P06LogDown)) = N3.frac (-52466239145304837271051640485705904079928548211273505393354322708310485868291893120049649606552672223353253191594936660877726900143098485035327964708308031043987) (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6275551155815096246589273032801363230788163369264098289327405975409995810784520878921706303969429749722826636025567676818978206365981070655400968192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52466239145304837271051640485705904079928548211273505393354322708310485868291893120049649606552672223353253191594936660877726900143098485035327964708308031043987 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000) * (6275551155815096246589273032801363230788163369264098289327405975409995810784520878921706303969429749722826636025567676818978206365981070655400968192000000000000000000000 : Int) = (3837514973459572446988197142109971619557594985754876860197658648448442177507818419805039630818338248119982454012401800204250621020330058653446736173469343131462280485381 : Int) * 642616438355465855650741558558859594832707929012643664827126371881983571024334938001582725526469606371617447529018130106263368331876461635113059142860800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) + ((q11EdgeS004G004082P06LogUp - q11EdgeS004G004082P06LogDown) / q11EdgeS004G004082P06LogDown)) + ((q11EdgeS004G004082P06LogK : Rat) * L2.hi)) = N3.frac (3837514973459572446988197142109971619557594985754876860197658648448442177507818419805039630818338248119982454012401800204250621020330058653446736173469343131462280485381) (6275551155815096246589273032801363230788163369264098289327405975409995810784520878921706303969429749722826636025567676818978206365981070655400968192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2091850385271698748863091010933787743596054456421366096442468658469998603594840292973902101323143249907608878675189225606326068788660356885133656064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (672354065852 : Int) * 2091850385271698748863091010933787743596054456421366096442468658469998603594840292973902101323143249907608878675189225606326068788660356885133656064000000000000000000000 ≤ (1279171657817793099799249207496425641744253271533638565496912848205770969771187993472903032061366046817460054151401626257522951756281097001472083511704270583884916870313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666855671252611259427762486397241197455018422280480707152101282411706699100929779576665878433975549226653326466001369113719532298547421099997771090058901932290120613888 rfl
  have hInt115 : (1279171657817793099799249207496425641744253271533638565496912848205770969771187993472903032061366046817460054151401626257522951756281097001472083511704270583884916870313 : Int) * 1099511627776 < ((672354065852 : Int)+1) * 2091850385271698748863091010933787743596054456421366096442468658469998603594840292973902101323143249907608878675189225606326068788660356885133656064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1424994714019087489435328524536546546141036034140885389290367376058291904493910513397236222889167700680955552209187856492606536490112935785135884973941098067709879386111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) + ((q11EdgeS004G004082P06LogK : Rat) * L2.lo))) = N3.frac (672354065852) 1099511627776 := root129_rdn_cert (672354065852 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6275551155815096246589273032801363230788163369264098289327405975409995810784520878921706303969429749722826636025567676818978206365981070655400968192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((672354065854 : Int)-1) * 6275551155815096246589273032801363230788163369264098289327405975409995810784520878921706303969429749722826636025567676818978206365981070655400968192000000000000000000000 < (3837514973459572446988197142109971619557594985754876860197658648448442177507818419805039630818338248119982454012401800204250621020330058653446736173469343131462280485381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534453646174901041401287879416628699964291315260281391072773364365487106896881119073976897763391228097973862272835069157324180439867125121772623931577175626342681542655 rfl
  have hInt119 : (3837514973459572446988197142109971619557594985754876860197658648448442177507818419805039630818338248119982454012401800204250621020330058653446736173469343131462280485381 : Int) * 1099511627776 ≤ (672354065854 : Int) * 6275551155815096246589273032801363230788163369264098289327405975409995810784520878921706303969429749722826636025567676818978206365981070655400968192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3741097509640195205187985153384734530823872054003816898254632611044508703887639759847729406206038521624852773752732607661654025926113945533628344260422824373657318457344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) + ((q11EdgeS004G004082P06LogUp - q11EdgeS004G004082P06LogDown) / q11EdgeS004G004082P06LogDown)) + ((q11EdgeS004G004082P06LogK : Rat) * L2.hi))) = N3.frac (672354065854) 1099511627776 := root129_rup_cert (672354065854 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082P06LogPositive.lo = N3.frac (168088516463) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G004082P06LogPositive.hi = N3.frac (336177032927) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (672354065852 : Int) * 274877906944 = (168088516463 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) + ((q11EdgeS004G004082P06LogK : Rat) * L2.lo))) = q11EdgeS004G004082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (672354065854 : Int) * 549755813888 = (336177032927 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082P06LogY * q11EdgeS004G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P06LogY) * q11EdgeS004G004082P06LogP6) / ((1 : Rat) - (q11EdgeS004G004082P06LogY ^ 2))))) + ((q11EdgeS004G004082P06LogUp - q11EdgeS004G004082P06LogDown) / q11EdgeS004G004082P06LogDown)) + ((q11EdgeS004G004082P06LogK : Rat) * L2.hi))) = q11EdgeS004G004082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082P06LogValue : QI := ⟨((168088516463 : Rat) / 274877906944), ((336177032927 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082P06LogValue_exact : logI q11EdgeS004G004082P06LogArgument = q11EdgeS004G004082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P06LogArgument q11EdgeS004G004082P06LogK q11EdgeS004G004082P06LogPositive q11EdgeS004G004082P06LogValue q11EdgeS004G004082P06LogK_exact q11EdgeS004G004082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P06LogArgument = N3.frac (209339577917213350112318652858706032242001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (209339577917213350112318652858706032242001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209339577917213350112318652858706032242000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P06LogPositive.lo = N3.frac (168088516463) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G004082P06LogPositive.hi = N3.frac (336177032927) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G004082P06LogValue.lo = N3.frac (168088516463) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G004082P06LogValue.hi = N3.frac (336177032927) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168088516463 : Int) * 274877906944 = (168088516463 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G004082P06LogPositive.lo = q11EdgeS004G004082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (336177032927 : Int) * 549755813888 = (336177032927 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G004082P06LogPositive.hi = q11EdgeS004G004082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P06AtanMagnitude : Rat := ((137103814425045470083 : Rat) / 66801924912500000000)
def q11EdgeS004G004082P06AtanReduced : Rat := ((66801924912500000000 : Rat) / 137103814425045470083)
def q11EdgeS004G004082P06AtanRatio : Rat := ((-3499964600045470083 : Rat) / 341009553762590940166)
def q11EdgeS004G004082P06AtanDown : Rat := ((-11284879653 : Rat) / 1099511627776)
def q11EdgeS004G004082P06AtanUp : Rat := ((-2821219913 : Rat) / 274877906944)
def q11EdgeS004G004082P06AtanIndex : Nat := 2
theorem q11EdgeS004G004082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P06AtanArgument = q11EdgeS004G004082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P06AtanArgument = N3.frac (137103814425045470083) (66801924912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (0 : Int) * 66801924912500000000 ≤ (137103814425045470083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137103814425045470083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P06AtanMagnitude = N3.frac (137103814425045470083) (66801924912500000000) := rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (137103814425045470083 : Int) * 66801924912500000000 = (137103814425045470083 : Int) * 66801924912500000000 := rfl
  have hBridge11 : q11EdgeS004G004082P06AtanArgument = q11EdgeS004G004082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P06AtanMagnitude = q11EdgeS004G004082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P06AtanMagnitude = N3.frac (137103814425045470083) (66801924912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (1 : Int) * 66801924912500000000 < (137103814425045470083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70301889512545470082 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 66801924912500000000 * (137103814425045470083 : Int) = (66801924912500000000 : Int) * 1 * (137103814425045470083 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P06AtanMagnitude) = N3.frac (66801924912500000000) (137103814425045470083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P06AtanReduced = N3.frac (66801924912500000000) (137103814425045470083) := rfl
  have hInt14 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (66801924912500000000 : Int) * 137103814425045470083 = (66801924912500000000 : Int) * 137103814425045470083 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P06AtanMagnitude) = q11EdgeS004G004082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P06AtanIndex_exact : atIdx q11EdgeS004G004082P06AtanReduced = q11EdgeS004G004082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P06AtanReduced = N3.frac (66801924912500000000) (137103814425045470083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (137103814425045470083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137103814425045470082 rfl
  have hInt12 : (1 : Int) * 137103814425045470083 ≤ (66801924912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397311584874954529917 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (137103814425045470083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137103814425045470082 rfl
  have hInt24 : (3 : Int) * 137103814425045470083 ≤ (66801924912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123103956024863589751 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (137103814425045470083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137103814425045470082 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (66801924912500000000 : Int) * 8 < (5 : Int) * 137103814425045470083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151103672825227350414 rfl
  have hBridge37 : q11EdgeS004G004082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G004082P06AtanIndex]
theorem q11EdgeS004G004082P06AtanRatio_exact : (q11EdgeS004G004082P06AtanReduced - (q11EdgeS004G004082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P06AtanReduced * ((q11EdgeS004G004082P06AtanIndex : Rat) / 4)) = q11EdgeS004G004082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P06AtanReduced = N3.frac (66801924912500000000) (137103814425045470083) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G004082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G004082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274207628850090940166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((66801924912500000000 : Int) * 2 - (1 : Int) * 137103814425045470083) * (274207628850090940166 : Int) = (-3499964600045470083 : Int) * 137103814425045470083 * 2 := rfl
  have hBridge16 : (q11EdgeS004G004082P06AtanReduced - ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3499964600045470083) (274207628850090940166) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66801924912500000000 : Int) * (1 : Int) * (137103814425045470083 : Int) = (33400962456250000000 : Int) * 137103814425045470083 * 2 := rfl
  have hBridge22 : (q11EdgeS004G004082P06AtanReduced * ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (33400962456250000000) (137103814425045470083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 137103814425045470083 + (33400962456250000000 : Int) * 1) * (137103814425045470083 : Int) = (170504776881295470083 : Int) * 1 * 137103814425045470083 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P06AtanReduced * ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (170504776881295470083) (137103814425045470083) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (274207628850090940166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (137103814425045470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341009553762590940166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170504776881295470083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3499964600045470083 : Int) * 137103814425045470083 * (341009553762590940166 : Int) = (-3499964600045470083 : Int) * 274207628850090940166 * (170504776881295470083 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P06AtanReduced - ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P06AtanReduced * ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3499964600045470083) (341009553762590940166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P06AtanRatio = N3.frac (-3499964600045470083) (341009553762590940166) := rfl
  have hInt35 : (341009553762590940166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (341009553762590940166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3499964600045470083 : Int) * 341009553762590940166 = (-3499964600045470083 : Int) * 341009553762590940166 := rfl
  have hBridge38 : ((q11EdgeS004G004082P06AtanReduced - ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P06AtanReduced * ((q11EdgeS004G004082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P06AtanDown_exact : rdn q11EdgeS004G004082P06AtanRatio = q11EdgeS004G004082P06AtanDown := by
  have hBridge1 : q11EdgeS004G004082P06AtanRatio = N3.frac (-3499964600045470083) (341009553762590940166) := rfl
  have hInt2 : 0 < (341009553762590940166 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-11284879653 : Int) * 341009553762590940166 ≤ (-3499964600045470083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179700478666994016990 rfl
  have hInt4 : (-3499964600045470083 : Int) * 1099511627776 < ((-11284879653 : Int)+1) * 341009553762590940166 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161309075095596923175 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P06AtanRatio) = N3.frac (-11284879653) 1099511627776 := root129_rdn_cert (-11284879653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11284879653 : Int) * 1099511627776 = (-11284879653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P06AtanRatio) = q11EdgeS004G004082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P06AtanUp_exact : rup q11EdgeS004G004082P06AtanRatio = q11EdgeS004G004082P06AtanUp := by
  have hBridge1 : q11EdgeS004G004082P06AtanRatio = N3.frac (-3499964600045470083) (341009553762590940166) := rfl
  have hInt2 : 0 < (341009553762590940166 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-11284879652 : Int)-1) * 341009553762590940166 < (-3499964600045470083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179700478666994016989 rfl
  have hInt4 : (-3499964600045470083 : Int) * 1099511627776 ≤ (-11284879652 : Int) * 341009553762590940166 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161309075095596923176 rfl
  have hBridge5 : (rup q11EdgeS004G004082P06AtanRatio) = N3.frac (-11284879652) 1099511627776 := root129_rup_cert (-11284879652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P06AtanUp = N3.frac (-2821219913) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-11284879652 : Int) * 274877906944 = (-2821219913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P06AtanRatio) = q11EdgeS004G004082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P06AtanH0 : Rat := ((994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G004082P06AtanH1 : Rat := ((822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G004082P06AtanH2 : Rat := ((136036988223585930083918201650553040419626927896635761458063407952713357957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G004082P06AtanH3 : Rat := ((16075200954460378144646858404053102476229803276951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G004082P06AtanH4 : Rat := ((13297037879181876681164255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P06AtanP1 : Rat := ((127348508782693400409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082P06AtanP2 : Rat := ((16217642689175738139674438587803201367281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082P06AtanP3 : Rat := ((2065292612437079904895352901818702822252526958201324004617929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082P06AtanP4 : Rat := ((263011934393775267433170123501068378935794539738992413420214063780296067857332961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082P06AtanP5 : Rat := ((33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082P06AtanP6 : Rat := ((4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082P06AtanH6_exact : hsum (-q11EdgeS004G004082P06AtanDown ^ 2) 6 0 = q11EdgeS004G004082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge8 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (-127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P06AtanH5_exact : hsum (-q11EdgeS004G004082P06AtanDown ^ 2) 5 1 = q11EdgeS004G004082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge8 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (-127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-127348508782693400409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH6)) = q11EdgeS004G004082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P06AtanDown ^ 2) 5 0 q11EdgeS004G004082P06AtanH6 q11EdgeS004G004082P06AtanH5 q11EdgeS004G004082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd4e9ecdd4a18c7c : q11EdgeS004G004082P06AtanH4 = N3.frac (13297037879181876681164255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanH4_exact : hsum (-q11EdgeS004G004082P06AtanDown ^ 2) 4 2 = q11EdgeS004G004082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge8 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (-127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P06AtanH4 = N3.frac (13297037879181876681164255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd4e9ecdd4a18c7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-127348508782693400409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-127348508782693400409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH5) = N3.frac (-127348508782693400409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-127348508782693400409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297037879181876681164255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH5)) = N3.frac (13297037879181876681164255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297037879181876681164255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297037879181876681164255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH5)) = q11EdgeS004G004082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P06AtanDown ^ 2) 4 1 q11EdgeS004G004082P06AtanH5 q11EdgeS004G004082P06AtanH4 q11EdgeS004G004082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ddb69cc94e9711d8 : q11EdgeS004G004082P06AtanH3 = N3.frac (16075200954460378144646858404053102476229803276951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanH3_exact : hsum (-q11EdgeS004G004082P06AtanDown ^ 2) 3 3 = q11EdgeS004G004082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge8 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (-127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P06AtanH3 = N3.frac (16075200954460378144646858404053102476229803276951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddb69cc94e9711d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P06AtanH4 = N3.frac (13297037879181876681164255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd4e9ecdd4a18c7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-127348508782693400409 : Int) * (13297037879181876681164255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-188150882793422227667822260858677140779242255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH4) = N3.frac (-188150882793422227667822260858677140779242255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-188150882793422227667822260858677140779242255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075200954460378144646858404053102476229803276951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH4)) = N3.frac (16075200954460378144646858404053102476229803276951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075200954460378144646858404053102476229803276951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075200954460378144646858404053102476229803276951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH4)) = q11EdgeS004G004082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P06AtanDown ^ 2) 3 2 q11EdgeS004G004082P06AtanH4 q11EdgeS004G004082P06AtanH3 q11EdgeS004G004082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad6c38e789a75668 : q11EdgeS004G004082P06AtanH2 = N3.frac (136036988223585930083918201650553040419626927896635761458063407952713357957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanH2_exact : hsum (-q11EdgeS004G004082P06AtanDown ^ 2) 2 4 = q11EdgeS004G004082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge8 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (-127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P06AtanH2 = N3.frac (136036988223585930083918201650553040419626927896635761458063407952713357957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad6c38e789a75668
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P06AtanH3 = N3.frac (16075200954460378144646858404053102476229803276951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddb69cc94e9711d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-127348508782693400409 : Int) * (16075200954460378144646858404053102476229803276951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2047152869932658799141181330337059817866432557379663460053909363672959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH3) = N3.frac (-2047152869932658799141181330337059817866432557379663460053909363672959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2047152869932658799141181330337059817866432557379663460053909363672959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136036988223585930083918201650553040419626927896635761458063407952713357957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH3)) = N3.frac (136036988223585930083918201650553040419626927896635761458063407952713357957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136036988223585930083918201650553040419626927896635761458063407952713357957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136036988223585930083918201650553040419626927896635761458063407952713357957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH3)) = q11EdgeS004G004082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P06AtanDown ^ 2) 2 3 q11EdgeS004G004082P06AtanH3 q11EdgeS004G004082P06AtanH2 q11EdgeS004G004082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f0d1581591cd302e : q11EdgeS004G004082P06AtanH1 = N3.frac (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanH1_exact : hsum (-q11EdgeS004G004082P06AtanDown ^ 2) 1 5 = q11EdgeS004G004082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge8 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (-127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P06AtanH1 = N3.frac (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0d1581591cd302e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P06AtanH2 = N3.frac (136036988223585930083918201650553040419626927896635761458063407952713357957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad6c38e789a75668
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-127348508782693400409 : Int) * (136036988223585930083918201650553040419626927896635761458063407952713357957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-17324107589562491500096857767231935048382698745711562899728385779098013309938069373441147204413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH2) = N3.frac (-17324107589562491500096857767231935048382698745711562899728385779098013309938069373441147204413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-17324107589562491500096857767231935048382698745711562899728385779098013309938069373441147204413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH2)) = N3.frac (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH2)) = q11EdgeS004G004082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P06AtanDown ^ 2) 1 4 q11EdgeS004G004082P06AtanH2 q11EdgeS004G004082P06AtanH1 q11EdgeS004G004082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8857e1831e743f4 : q11EdgeS004G004082P06AtanH0 = N3.frac (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanH0_exact : hsum (-q11EdgeS004G004082P06AtanDown ^ 2) 0 6 = q11EdgeS004G004082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge8 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (-127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P06AtanH0 = N3.frac (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8857e1831e743f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P06AtanH1 = N3.frac (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0d1581591cd302e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-127348508782693400409 : Int) * (822303036506781694247583066301975868316896093011074181740911833854217300385616797550720080028968521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-34906355155539780151426971786432216391913860614800445049730118533806668461173835683945618249043926670902216975436508363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH1) = N3.frac (-34906355155539780151426971786432216391913860614800445049730118533806668461173835683945618249043926670902216975436508363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-34906355155539780151426971786432216391913860614800445049730118533806668461173835683945618249043926670902216975436508363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH1)) = N3.frac (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P06AtanDown ^ 2)) * q11EdgeS004G004082P06AtanH1)) = q11EdgeS004G004082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P06AtanDown ^ 2) 0 5 q11EdgeS004G004082P06AtanH1 q11EdgeS004G004082P06AtanH0 q11EdgeS004G004082P06AtanH1_exact hBridge33
theorem q11EdgeS004G004082P06AtanP0_exact : (q11EdgeS004G004082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c96fff0369cba7d5 : q11EdgeS004G004082P06AtanP1 = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanP1_exact : (q11EdgeS004G004082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P06AtanP1 = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c96fff0369cba7d5
  have hBridge2 : q11EdgeS004G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge10 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (127348508782693400409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06AtanP0 * (q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127348508782693400409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (127348508782693400409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P06AtanP0 * (q11EdgeS004G004082P06AtanDown ^ 2)) = q11EdgeS004G004082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06AtanDown ^ 2) 0 q11EdgeS004G004082P06AtanP0 q11EdgeS004G004082P06AtanP1 q11EdgeS004G004082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0f334ee8d072bad : q11EdgeS004G004082P06AtanP2 = N3.frac (16217642689175738139674438587803201367281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanP2_exact : (q11EdgeS004G004082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P06AtanP2 = N3.frac (16217642689175738139674438587803201367281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0f334ee8d072bad
  have hBridge2 : q11EdgeS004G004082P06AtanP1 = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c96fff0369cba7d5
  have hBridge3 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge10 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127348508782693400409 : Int) * (127348508782693400409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16217642689175738139674438587803201367281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06AtanP1 * (q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (16217642689175738139674438587803201367281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16217642689175738139674438587803201367281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16217642689175738139674438587803201367281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P06AtanP1 * (q11EdgeS004G004082P06AtanDown ^ 2)) = q11EdgeS004G004082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06AtanDown ^ 2) 1 q11EdgeS004G004082P06AtanP1 q11EdgeS004G004082P06AtanP2 q11EdgeS004G004082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be3d8c3fef2cb923 : q11EdgeS004G004082P06AtanP3 = N3.frac (2065292612437079904895352901818702822252526958201324004617929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanP3_exact : (q11EdgeS004G004082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P06AtanP3 = N3.frac (2065292612437079904895352901818702822252526958201324004617929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be3d8c3fef2cb923
  have hBridge2 : q11EdgeS004G004082P06AtanP2 = N3.frac (16217642689175738139674438587803201367281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0f334ee8d072bad
  have hBridge3 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge10 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16217642689175738139674438587803201367281 : Int) * (127348508782693400409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2065292612437079904895352901818702822252526958201324004617929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06AtanP2 * (q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (2065292612437079904895352901818702822252526958201324004617929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2065292612437079904895352901818702822252526958201324004617929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2065292612437079904895352901818702822252526958201324004617929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P06AtanP2 * (q11EdgeS004G004082P06AtanDown ^ 2)) = q11EdgeS004G004082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06AtanDown ^ 2) 2 q11EdgeS004G004082P06AtanP2 q11EdgeS004G004082P06AtanP3 q11EdgeS004G004082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e343539b3f88bbd0 : q11EdgeS004G004082P06AtanP4 = N3.frac (263011934393775267433170123501068378935794539738992413420214063780296067857332961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanP4_exact : (q11EdgeS004G004082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P06AtanP4 = N3.frac (263011934393775267433170123501068378935794539738992413420214063780296067857332961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e343539b3f88bbd0
  have hBridge2 : q11EdgeS004G004082P06AtanP3 = N3.frac (2065292612437079904895352901818702822252526958201324004617929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be3d8c3fef2cb923
  have hBridge3 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge10 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2065292612437079904895352901818702822252526958201324004617929 : Int) * (127348508782693400409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (263011934393775267433170123501068378935794539738992413420214063780296067857332961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06AtanP3 * (q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (263011934393775267433170123501068378935794539738992413420214063780296067857332961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263011934393775267433170123501068378935794539738992413420214063780296067857332961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (263011934393775267433170123501068378935794539738992413420214063780296067857332961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P06AtanP3 * (q11EdgeS004G004082P06AtanDown ^ 2)) = q11EdgeS004G004082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06AtanDown ^ 2) 3 q11EdgeS004G004082P06AtanP3 q11EdgeS004G004082P06AtanP4 q11EdgeS004G004082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_28bee40aa3ebc46a : q11EdgeS004G004082P06AtanP5 = N3.frac (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanP5_exact : (q11EdgeS004G004082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P06AtanP5 = N3.frac (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28bee40aa3ebc46a
  have hBridge2 : q11EdgeS004G004082P06AtanP4 = N3.frac (263011934393775267433170123501068378935794539738992413420214063780296067857332961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e343539b3f88bbd0
  have hBridge3 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge10 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263011934393775267433170123501068378935794539738992413420214063780296067857332961 : Int) * (127348508782693400409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06AtanP4 * (q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P06AtanP4 * (q11EdgeS004G004082P06AtanDown ^ 2)) = q11EdgeS004G004082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06AtanDown ^ 2) 4 q11EdgeS004G004082P06AtanP4 q11EdgeS004G004082P06AtanP5 q11EdgeS004G004082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2071b84a5a63d053 : q11EdgeS004G004082P06AtanP6 = N3.frac (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanP6_exact : (q11EdgeS004G004082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P06AtanP6 = N3.frac (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2071b84a5a63d053
  have hBridge2 : q11EdgeS004G004082P06AtanP5 = N3.frac (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28bee40aa3ebc46a
  have hBridge3 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11284879653 : Int) * (-11284879653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127348508782693400409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P06AtanDown ^ 2) = (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanDown) := pow_two q11EdgeS004G004082P06AtanDown
  have hBridge10 : (q11EdgeS004G004082P06AtanDown ^ 2) = N3.frac (127348508782693400409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33494177637098870073727989008268075585089756083989770266870489450358415436782443886599929930806581049 : Int) * (127348508782693400409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P06AtanP5 * (q11EdgeS004G004082P06AtanDown ^ 2)) = N3.frac (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P06AtanP5 * (q11EdgeS004G004082P06AtanDown ^ 2)) = q11EdgeS004G004082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P06AtanDown ^ 2) 5 q11EdgeS004G004082P06AtanP5 q11EdgeS004G004082P06AtanP6 q11EdgeS004G004082P06AtanP5_exact hBridge19
def q11EdgeS004G004082P06AtanSeries : QI := ⟨((-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013 : Rat) / (5005 * 2 ^ 520)), ((-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G004082P06AtanShifted : QI := ⟨((742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107 : Rat) / (477313995361328125 * 2 ^ 520)), ((148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G004082P06AtanPositive : QI := ⟨((366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G004082P06AtanValue : QI := ⟨((614303686159 : Rat) / 549755813888), ((38393980385 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_3644319f0933f1db : q11EdgeS004G004082P06AtanSeries.lo = N3.frac (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1250db687dbf2261 : q11EdgeS004G004082P06AtanSeries.hi = N3.frac (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanSeries_exact : atser q11EdgeS004G004082P06AtanRatio = q11EdgeS004G004082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P06AtanRatio q11EdgeS004G004082P06AtanDown q11EdgeS004G004082P06AtanUp q11EdgeS004G004082P06AtanH0 q11EdgeS004G004082P06AtanP6 q11EdgeS004G004082P06AtanSeries
    q11EdgeS004G004082P06AtanDown_exact q11EdgeS004G004082P06AtanUp_exact q11EdgeS004G004082P06AtanH0_exact q11EdgeS004G004082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P06AtanDown = N3.frac (-11284879653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P06AtanUp = N3.frac (-2821219913) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082P06AtanH0 = N3.frac (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8857e1831e743f4
  have hBridge7 : q11EdgeS004G004082P06AtanP6 = N3.frac (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2071b84a5a63d053
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11284879653 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11284879652 rfl
  have hBridge11 : q11EdgeS004G004082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-11284879653 : Int) * (994131296708304267237377454249373139400544816378636251994754122149615527808022686096729515394604021176151818992532348441397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-11218652042634048701480155354539689328825940815465893384023781455784072891533610900495388898121117184562736790987767257870627268195241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanH0) = N3.frac (-11218652042634048701480155354539689328825940815465893384023781455784072891533610900495388898121117184562736790987767257870627268195241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G004082P06AtanDown) = N3.frac (11284879653) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11284879653) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11284879653 : Int) * (4265433574987178341059108805781187341991123178912553339599067754480471057833602131576550249148894480095363897317268249041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (48134904561595858596900231432673249805816778468326951848318718880305067426401802954325640718552439885872185544466421749145717662773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G004082P06AtanDown) * q11EdgeS004G004082P06AtanP6) = N3.frac (48134904561595858596900231432673249805816778468326951848318718880305067426401802954325640718552439885872185544466421749145717662773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (48134904561595858596900231432673249805816778468326951848318718880305067426401802954325640718552439885872185544466421749145717662773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (48134904561595858596900231432673249805816778468326951848318718880305067426401802954325640718552439885872185544466421749145717662773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G004082P06AtanDown) * q11EdgeS004G004082P06AtanP6) / (13 : Rat)) = N3.frac (48134904561595858596900231432673249805816778468326951848318718880305067426401802954325640718552439885872185544466421749145717662773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-11218652042634048701480155354539689328825940815465893384023781455784072891533610900495388898121117184562736790987767257870627268195241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (48134904561595858596900231432673249805816778468326951848318718880305067426401802954325640718552439885872185544466421749145717662773 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanH0) - (((-q11EdgeS004G004082P06AtanDown) * q11EdgeS004G004082P06AtanP6) / (13 : Rat))) = N3.frac (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-11218652042634048701480155354539689328825940815465893384023781455784072891533610900495388898121117184562736790987767257870627268195241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (48134904561595858596900231432673249805816778468326951848318718880305067426401802954325640718552439885872185544466421749145717662773 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-176312735502965114170035137195939036257723566378109314337341823157641909737771113589091821114935281478237506148789982604294827649399202473671505446876394441803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanH0) + (((-q11EdgeS004G004082P06AtanDown) * q11EdgeS004G004082P06AtanP6) / (13 : Rat))) = N3.frac (-176312735502965114170035137195939036257723566378109314337341823157641909737771113589091821114935281478237506148789982604294827649399202473671505446876394441803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2821219913 : Int) * 1099511627776 - (-11284879653 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G004082P06AtanUp - q11EdgeS004G004082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-176312735502965114170035137195939036257723566378109314337341823157641909737771113589091821114935281478237506148789982604294827649399202473671505446876394441803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanH0) + (((-q11EdgeS004G004082P06AtanDown) * q11EdgeS004G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P06AtanUp - q11EdgeS004G004082P06AtanDown)) = N3.frac (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G004082P06AtanSeries.lo = N3.frac (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3644319f0933f1db
  have hBridge53 : q11EdgeS004G004082P06AtanSeries.hi = N3.frac (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1250db687dbf2261
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanH0) - (((-q11EdgeS004G004082P06AtanDown) * q11EdgeS004G004082P06AtanP6) / (13 : Rat))) = q11EdgeS004G004082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G004082P06AtanDown * q11EdgeS004G004082P06AtanH0) + (((-q11EdgeS004G004082P06AtanDown) * q11EdgeS004G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P06AtanUp - q11EdgeS004G004082P06AtanDown)) = q11EdgeS004G004082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3d07f54cedb2522a : q11EdgeS004G004082P06AtanShifted.lo = N3.frac (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_754f0f15a955d532 : q11EdgeS004G004082P06AtanShifted.hi = N3.frac (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanShifted_exact : atanS q11EdgeS004G004082P06AtanReduced = q11EdgeS004G004082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P06AtanReduced q11EdgeS004G004082P06AtanRatio q11EdgeS004G004082P06AtanIndex q11EdgeS004G004082P06AtanSeries q11EdgeS004G004082P06AtanShifted
    q11EdgeS004G004082P06AtanIndex_exact q11EdgeS004G004082P06AtanRatio_exact q11EdgeS004G004082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P06AtanSeries.lo = N3.frac (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3644319f0933f1db
  have hBridge9 : q11EdgeS004G004082P06AtanSeries.hi = N3.frac (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1250db687dbf2261
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-176312735502965114170035174259815548686534685991287517495744173636561330349524036794505358949837199807625780979533335889673539770982071712816252289078994777013 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G004082P06AtanSeries.lo) = N3.frac (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-176312735487340762675703596077874142122608769017837580633303642547591829154846128036298894186233149432404728833135048814032187501807485355396667578918412110923 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G004082P06AtanSeries.hi) = N3.frac (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P06AtanShifted.lo = N3.frac (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d07f54cedb2522a
  have hBridge21 : q11EdgeS004G004082P06AtanShifted.hi = N3.frac (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_754f0f15a955d532
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G004082P06AtanSeries.lo) = q11EdgeS004G004082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G004082P06AtanSeries.hi) = q11EdgeS004G004082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eb1b93d98fb02d33 : q11EdgeS004G004082P06AtanPositive.lo = N3.frac (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75e63eeb02d9a6b9 : q11EdgeS004G004082P06AtanPositive.hi = N3.frac (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P06AtanPositive_exact : atanP q11EdgeS004G004082P06AtanMagnitude = q11EdgeS004G004082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P06AtanMagnitude q11EdgeS004G004082P06AtanReduced q11EdgeS004G004082P06AtanShifted q11EdgeS004G004082P06AtanPositive
    q11EdgeS004G004082P06AtanReduced_exact q11EdgeS004G004082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P06AtanMagnitude = N3.frac (137103814425045470083) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (1 : Int) * 66801924912500000000 < (137103814425045470083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70301889512545470082 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P06AtanShifted.lo = N3.frac (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d07f54cedb2522a
  have hBridge24 : q11EdgeS004G004082P06AtanShifted.hi = N3.frac (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_754f0f15a955d532
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (148558844290749703757598101805424189767487053795605023422659321881076002086972330894090122591800088646957082206062401922051962962823299345836314989206497156175842411144107809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P06AtanShifted.hi) = N3.frac (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (742794221452258464513287413178425360022159301978670647490812660418603837512566317407155411983576946545403071777157867507114974927600710824806738741014454320381263742408150107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P06AtanShifted.lo) = N3.frac (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P06AtanPositive.lo = N3.frac (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb1b93d98fb02d33
  have hBridge46 : q11EdgeS004G004082P06AtanPositive.hi = N3.frac (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75e63eeb02d9a6b9
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P06AtanShifted.hi) = q11EdgeS004G004082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P06AtanShifted.lo) = q11EdgeS004G004082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P06AtanValue_exact : atanI q11EdgeS004G004082P06AtanArgument = q11EdgeS004G004082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P06AtanArgument q11EdgeS004G004082P06AtanMagnitude q11EdgeS004G004082P06AtanPositive q11EdgeS004G004082P06AtanValue
    q11EdgeS004G004082P06AtanMagnitude_exact q11EdgeS004G004082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P06AtanArgument = N3.frac (137103814425045470083) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (0 : Int) * 66801924912500000000 ≤ (137103814425045470083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137103814425045470083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P06AtanPositive.lo = N3.frac (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb1b93d98fb02d33
  have hBridge10 : q11EdgeS004G004082P06AtanPositive.hi = N3.frac (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75e63eeb02d9a6b9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1228607372318 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123021332615327635871315290646734952310389410267464246322062874626186617427972489631990342395590536912067731831476692135726927798692762155712416621574511323786796942925758464 rfl
  have hInt13 : (366138333008372450241801201036029109275389230958437788974846952044982156894909928052767787357086296941635736149445444620397575158504080552099324388096057158123822471792470239 : Int) * 1099511627776 < ((1228607372318 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 204645067235076165317004998005707722826496458541446539105214591320236375592135433311824993846232469218736025249692070972295719581550365688925768990122026276213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P06AtanPositive.lo) = N3.frac (1228607372318) 1099511627776 := root129_rdn_cert (1228607372318 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1228607372320 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 615106673884832565796289232953017328367544624588371894197179931231131595086511636842145563048079995748480295831280300544693106968003555631224973590062709489444454360204443647 rfl
  have hInt17 : (1830691665043352305491900761025101230221930129007854481375140855931909727032526913975794712586357679471156403406426940358402809606065407742572024330004395447233015312567153573 : Int) * 1099511627776 ≤ (1228607372320 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1023225325367186440145312210309196047316884719456182032939207398500983370014027977876931118161035034905538489574563514995420129933212083591965954468419978510555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G004082P06AtanPositive.hi) = N3.frac (1228607372320) 1099511627776 := root129_rup_cert (1228607372320 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P06AtanValue.lo = N3.frac (614303686159) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G004082P06AtanValue.hi = N3.frac (38393980385) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1228607372318 : Int) * 549755813888 = (614303686159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P06AtanPositive.lo) = q11EdgeS004G004082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1228607372320 : Int) * 34359738368 = (38393980385 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P06AtanPositive.hi) = q11EdgeS004G004082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P06 : EV := ⟨⟨((-3141076067 : Rat) / 17179869184), ((-201028868285 : Rat) / 1099511627776)⟩, ⟨((168088516463 : Rat) / 549755813888), ((336177032927 : Rat) / 1099511627776)⟩, ⟨((614303686159 : Rat) / 549755813888), ((38393980385 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G004082P06AtU_exact : edge q11EdgeS004G004082P06U q11EdgeS004G004082Y = q11EdgeS004G004082P06 := by
  refine q11Edge082_exact q11EdgeS004G004082P06U q11EdgeS004G004082Y q11EdgeS004G004082P06LogArgument q11EdgeS004G004082P06AtanArgument q11EdgeS004G004082P06LogValue q11EdgeS004G004082P06AtanValue q11EdgeS004G004082P06
    q11EdgeS004G004082P06LogArgument_exact q11EdgeS004G004082P06AtanArgument_exact q11EdgeS004G004082P06LogValue_exact q11EdgeS004G004082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P06U = N3.frac (411311443275136410249) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (411311443275136410249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411311443275136410249 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P06LogValue.lo = N3.frac (168088516463) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G004082P06LogValue.hi = N3.frac (336177032927) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (168088516463 : Int) * (549755813888 : Int) = (168088516463 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.lo) = N3.frac (168088516463) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (336177032927 : Int) * (1099511627776 : Int) = (336177032927 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.hi) = N3.frac (336177032927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P06AtanValue.lo = N3.frac (614303686159) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G004082P06AtanValue.hi = N3.frac (38393980385) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((168088516463 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-381667297425 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.lo) - (1 : Rat)) = N3.frac (-381667297425) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7410873875811978385301281177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (411311443275136410249 : Int) * (-381667297425 : Int) * (7410873875811978385301281177600 : Int) = (-6279365078191900175918076052353 : Int) * 337007526277920005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.lo) - (1 : Rat))) = N3.frac (-6279365078191900175918076052353) (7410873875811978385301281177600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (614303686159 : Int) * (1157949043095621622703325184 : Int) = (769437538429977816301640625 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.lo) = N3.frac (769437538429977816301640625) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7410873875811978385301281177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7410873875811978385301281177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6279365078191900175918076052353 : Int) * 1157949043095621622703325184 + (769437538429977816301640625 : Int) * 7410873875811978385301281177600) * (7410873875811978385301281177600 : Int) = (-1354964832240042151587576052353 : Int) * 7410873875811978385301281177600 * 1157949043095621622703325184 := rfl
  have hBridge57 : ((q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.lo)) = N3.frac (-1354964832240042151587576052353) (7410873875811978385301281177600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((336177032927 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-763334594849 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.hi) - (1 : Rat)) = N3.frac (-763334594849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (411311443275136410249 : Int) * (-763334594849 : Int) * (370543693790598919265064058880000 : Int) = (-313968253909183697352628666207401 : Int) * 337007526277920005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.hi) - (1 : Rat))) = N3.frac (-313968253909183697352628666207401) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (72371815193476351418957824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (38393980385 : Int) * (72371815193476351418957824 : Int) = (48089846151951897024609375 : Int) * 67401505255584001 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.hi) = N3.frac (48089846151951897024609375) (72371815193476351418957824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (72371815193476351418957824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10014694426772943763920650240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-313968253909183697352628666207401 : Int) * 72371815193476351418957824 + (48089846151951897024609375 : Int) * 370543693790598919265064058880000) * (10014694426772943763920650240000 : Int) = (-1831033557059188772611585573173 : Int) * 370543693790598919265064058880000 * 72371815193476351418957824 := rfl
  have hBridge77 : ((q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.hi)) = N3.frac (-1831033557059188772611585573173) (10014694426772943763920650240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7410873875811978385301281177600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-201028868288 : Int) * 7410873875811978385301281177600 ≤ (-1354964832240042151587576052353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4102761412525081108560710991872 rfl
  have hInt80 : (-1354964832240042151587576052353 : Int) * 1099511627776 < ((-201028868288 : Int)+1) * 7410873875811978385301281177600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308112463286897276740570185727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.lo))) = N3.frac (-201028868288) 1099511627776 := root129_rdn_cert (-201028868288 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10014694426772943763920650240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-201028868285 : Int)-1) * 10014694426772943763920650240000 < (-1831033557059188772611585573173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9648360993461495896671101386751 rfl
  have hInt84 : (-1831033557059188772611585573173 : Int) * 1099511627776 ≤ (-201028868285 : Int) * 10014694426772943763920650240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366333433311447867249548853248 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.hi))) = N3.frac (-201028868285) 1099511627776 := root129_rup_cert (-201028868285 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P06.g.lo = N3.frac (-3141076067) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-201028868288 : Int) * 17179869184 = (-3141076067 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.lo))) = q11EdgeS004G004082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P06.g.hi = N3.frac (-201028868285) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-201028868285 : Int) * 1099511627776 = (-201028868285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P06AtanValue.hi))) = q11EdgeS004G004082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P06.l.lo = N3.frac (168088516463) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (168088516463 : Int) * 549755813888 = (168088516463 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.lo) = q11EdgeS004G004082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P06.l.hi = N3.frac (336177032927) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (336177032927 : Int) * 1099511627776 = (336177032927 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P06LogValue.hi) = q11EdgeS004G004082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P06.a.lo = N3.frac (614303686159) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (614303686159 : Int) * 549755813888 = (614303686159 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G004082P06AtanValue.lo = q11EdgeS004G004082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P06.a.hi = N3.frac (38393980385) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (38393980385 : Int) * 34359738368 = (38393980385 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G004082P06AtanValue.hi = q11EdgeS004G004082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P06_exact : edge (q11EdgeS004G004082X - pinnedEdge 6) q11EdgeS004G004082Y = q11EdgeS004G004082P06 := by
  rw [q11EdgeS004G004082P06U_exact]
  exact q11EdgeS004G004082P06AtU_exact

end Li2Lean.P0.Q11Data
end
