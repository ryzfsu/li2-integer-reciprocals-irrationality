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
def q11EdgeS004G004082P02U : Rat := ((579815206414096412749 : Rat) / 337007526277920005000)
def q11EdgeS004G004082P02LogArgument : Rat := ((376348148137158823089227011639590169737001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082P02AtanArgument : Rat := ((579815206414096412749 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082P02U_exact : q11EdgeS004G004082X - pinnedEdge 2 = q11EdgeS004G004082P02U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (16 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (579815206414096412749 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 2) = N3.frac (579815206414096412749) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P02U = N3.frac (579815206414096412749) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (579815206414096412749 : Int) * 337007526277920005000 = (579815206414096412749 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 2) = q11EdgeS004G004082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P02LogArgument_exact : q11EdgeS004G004082P02U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P02LogArgument := by
  have hBridge1 : q11EdgeS004G004082P02U = N3.frac (579815206414096412749) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (579815206414096412749 : Int) * (579815206414096412749 : Int) * (113574072767962942699154789179200025000000 : Int) = (336185673589021229895320761639590169737001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082P02U * q11EdgeS004G004082P02U) = N3.frac (336185673589021229895320761639590169737001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02U ^ 2) = (q11EdgeS004G004082P02U * q11EdgeS004G004082P02U) := pow_two q11EdgeS004G004082P02U
  have hBridge8 : (q11EdgeS004G004082P02U ^ 2) = N3.frac (336185673589021229895320761639590169737001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((336185673589021229895320761639590169737001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (376348148137158823089227011639590169737001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P02U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (376348148137158823089227011639590169737001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P02LogArgument = N3.frac (376348148137158823089227011639590169737001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376348148137158823089227011639590169737001 : Int) * 113574072767962942699154789179200025000000 = (376348148137158823089227011639590169737001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082P02U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P02AtanArgument_exact : q11EdgeS004G004082P02U / q11EdgeS004G004082Y = q11EdgeS004G004082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P02U = N3.frac (579815206414096412749) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (579815206414096412749 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (579815206414096412749 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P02U / q11EdgeS004G004082Y) = N3.frac (579815206414096412749) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P02AtanArgument = N3.frac (579815206414096412749) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (579815206414096412749 : Int) * 200405774737500000000 = (579815206414096412749 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P02U / q11EdgeS004G004082Y) = q11EdgeS004G004082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P02LogK : Int := 2
def q11EdgeS004G004082P02LogDown : Rat := ((910857458229 : Rat) / 1099511627776)
def q11EdgeS004G004082P02LogUp : Rat := ((455428729115 : Rat) / 549755813888)
def q11EdgeS004G004082P02LogY : Rat := ((-188654169547 : Rat) / 2010369086005)
theorem q11EdgeS004G004082P02LogK_exact : logRed q11EdgeS004G004082P02LogArgument = q11EdgeS004G004082P02LogK := by
  have hBridge1 : q11EdgeS004G004082P02LogArgument = N3.frac (376348148137158823089227011639590169737001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37285628201843347057461715762607474263001 : Int) * 376348148137158823089227011639590169737001 + (-123552645281667048837787750078516434335059 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P02LogArgument.num = (376348148137158823089227011639590169737001 : Int) ∧ q11EdgeS004G004082P02LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (37285628201843347057461715762607474263001) (-123552645281667048837787750078516434335059) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 376348148137158823089227011639590169737001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (376348148137158823089227011639590169737001 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 376348148137158823089227011639590169737001 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (454296291071851770796619156716800100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (376348148137158823089227011639590169737001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (376348148137158823089227011639590169737001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P02LogArgument / pow2z (2 : Int)) = N3.frac (376348148137158823089227011639590169737001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (454296291071851770796619156716800100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454296291071851770796619156716800099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (376348148137158823089227011639590169737001 : Int) * 3 ≤ (4 : Int) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688140719875930613918795591948429890788997 rfl
  have hBridge42 : (q11EdgeS004G004082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (454296291071851770796619156716800100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454296291071851770796619156716800099999999 rfl
  have hInt45 : (2 : Int) * 454296291071851770796619156716800100000000 ≤ (376348148137158823089227011639590169737001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220451862267772927674442721485170309211003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 376348148137158823089227011639590169737001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G004082P02LogDown_exact : rdn (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK) = q11EdgeS004G004082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogArgument = N3.frac (376348148137158823089227011639590169737001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (454296291071851770796619156716800100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (376348148137158823089227011639590169737001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (376348148137158823089227011639590169737001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK) = N3.frac (376348148137158823089227011639590169737001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (454296291071851770796619156716800100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (910857458229 : Int) * 454296291071851770796619156716800100000000 ≤ (376348148137158823089227011639590169737001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201829730615188863839934304765080426539776 rfl
  have hInt18 : (376348148137158823089227011639590169737001 : Int) * 1099511627776 < ((910857458229 : Int)+1) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252466560456662906956684851951719673460223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK)) = N3.frac (910857458229) 1099511627776 := root129_rdn_cert (910857458229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P02LogDown = N3.frac (910857458229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (910857458229 : Int) * 1099511627776 = (910857458229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK)) = q11EdgeS004G004082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P02LogUp_exact : rup (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK) = q11EdgeS004G004082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogArgument = N3.frac (376348148137158823089227011639590169737001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (454296291071851770796619156716800100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (376348148137158823089227011639590169737001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (376348148137158823089227011639590169737001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK) = N3.frac (376348148137158823089227011639590169737001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (454296291071851770796619156716800100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((910857458230 : Int)-1) * 454296291071851770796619156716800100000000 < (376348148137158823089227011639590169737001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201829730615188863839934304765080426539775 rfl
  have hInt18 : (376348148137158823089227011639590169737001 : Int) * 1099511627776 ≤ (910857458230 : Int) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252466560456662906956684851951719673460224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK)) = N3.frac (910857458230) 1099511627776 := root129_rup_cert (910857458230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P02LogUp = N3.frac (455428729115) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (910857458230 : Int) * 549755813888 = (455428729115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P02LogArgument / pow2z q11EdgeS004G004082P02LogK)) = q11EdgeS004G004082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P02LogY_exact : logCoordinate q11EdgeS004G004082P02LogDown = q11EdgeS004G004082P02LogY := by
  have hBridge1 : q11EdgeS004G004082P02LogDown = N3.frac (910857458229) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((910857458229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-188654169547 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P02LogDown - (1 : Rat)) = N3.frac (-188654169547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((910857458229 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2010369086005 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P02LogDown + (1 : Rat)) = N3.frac (2010369086005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-188654169547 : Int) * 1099511627776 * (2010369086005 : Int) = (-188654169547 : Int) * 1099511627776 * (2010369086005 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P02LogDown - (1 : Rat)) / (q11EdgeS004G004082P02LogDown + (1 : Rat))) = N3.frac (-188654169547) (2010369086005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P02LogDown = ((q11EdgeS004G004082P02LogDown - (1 : Rat)) / (q11EdgeS004G004082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P02LogDown = N3.frac (-188654169547) (2010369086005) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt23 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-188654169547 : Int) * 2010369086005 = (-188654169547 : Int) * 2010369086005 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P02LogDown = q11EdgeS004G004082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P02LogH0 : Rat := ((107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716 : Rat) / 106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875)
def q11EdgeS004G004082P02LogH1 : Rat := ((8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449 : Rat) / 26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875)
def q11EdgeS004G004082P02LogH2 : Rat := ((1315412225539383856681954169468495832788299318277883721467055784782739848736 : Rat) / 6535667941382789418899809455694213792396188745960210235516455834528389046875)
def q11EdgeS004G004082P02LogH3 : Rat := ((232608744660317839845001608628852139404236114158729 : Rat) / 1617105611215959664353206521465156195707780357061875)
def q11EdgeS004G004082P02LogH4 : Rat := ((44777736042797583955127156 : Rat) / 400116802334493329599142475)
def q11EdgeS004G004082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P02LogP1 : Rat := ((35590395687468222185209 : Rat) / 4041583861964579086860025)
def q11EdgeS004G004082P02LogP2 : Rat := ((1266676265190556627651259449601887891098373681 : Rat) / 16334400113292521862153601226920769653613943000625)
def q11EdgeS004G004082P02LogP3 : Rat := ((45081509486056340762728546460218955119078690902438630991103873084329 : Rat) / 66016847892755448675755651067618321135315037837981921570873291257862515625)
def q11EdgeS004G004082P02LogP4 : Rat := ((1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761 : Rat) / 266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625)
def q11EdgeS004G004082P02LogP5 : Rat := ((57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049 : Rat) / 1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625)
def q11EdgeS004G004082P02LogP6 : Rat := ((2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241 : Rat) / 4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625)
theorem q11EdgeS004G004082P02LogH6_exact : hsum (q11EdgeS004G004082P02LogY ^ 2) 6 0 = q11EdgeS004G004082P02LogH6 := by
  have hBridge1 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt2 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge6 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge8 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P02LogH5_exact : hsum (q11EdgeS004G004082P02LogY ^ 2) 5 1 = q11EdgeS004G004082P02LogH5 := by
  have hBridge1 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt2 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge6 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge8 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35590395687468222185209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4041583861964579086860025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH6)) = q11EdgeS004G004082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 5 0 q11EdgeS004G004082P02LogH6 q11EdgeS004G004082P02LogH5 q11EdgeS004G004082P02LogH6_exact hBridge32
theorem q11EdgeS004G004082P02LogH4_exact : hsum (q11EdgeS004G004082P02LogY ^ 2) 4 2 = q11EdgeS004G004082P02LogH4 := by
  have hBridge1 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt2 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge6 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge8 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogH4 = N3.frac (44777736042797583955127156) (400116802334493329599142475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44457422481610369955460275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35590395687468222185209 : Int) * (1 : Int) * (44457422481610369955460275 : Int) = (35590395687468222185209 : Int) * 4041583861964579086860025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH5) = N3.frac (35590395687468222185209) (44457422481610369955460275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44457422481610369955460275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (400116802334493329599142475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44457422481610369955460275 + (35590395687468222185209 : Int) * 9) * (400116802334493329599142475 : Int) = (44777736042797583955127156 : Int) * 9 * 44457422481610369955460275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH5)) = N3.frac (44777736042797583955127156) (400116802334493329599142475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400116802334493329599142475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (400116802334493329599142475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44777736042797583955127156 : Int) * 400116802334493329599142475 = (44777736042797583955127156 : Int) * 400116802334493329599142475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH5)) = q11EdgeS004G004082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 4 1 q11EdgeS004G004082P02LogH5 q11EdgeS004G004082P02LogH4 q11EdgeS004G004082P02LogH5_exact hBridge32
theorem q11EdgeS004G004082P02LogH3_exact : hsum (q11EdgeS004G004082P02LogY ^ 2) 3 3 = q11EdgeS004G004082P02LogH3 := by
  have hBridge1 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt2 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge6 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge8 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogH3 = N3.frac (232608744660317839845001608628852139404236114158729) (1617105611215959664353206521465156195707780357061875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P02LogH4 = N3.frac (44777736042797583955127156) (400116802334493329599142475) := rfl
  have hInt19 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (400116802334493329599142475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1617105611215959664353206521465156195707780357061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35590395687468222185209 : Int) * (44777736042797583955127156 : Int) * (1617105611215959664353206521465156195707780357061875 : Int) = (1593657343752173508829248419544111445981777435604 : Int) * 4041583861964579086860025 * 400116802334493329599142475 := rfl
  have hBridge23 : ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH4) = N3.frac (1593657343752173508829248419544111445981777435604) (1617105611215959664353206521465156195707780357061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1617105611215959664353206521465156195707780357061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1617105611215959664353206521465156195707780357061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1617105611215959664353206521465156195707780357061875 + (1593657343752173508829248419544111445981777435604 : Int) * 7) * (1617105611215959664353206521465156195707780357061875 : Int) = (232608744660317839845001608628852139404236114158729 : Int) * 7 * 1617105611215959664353206521465156195707780357061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH4)) = N3.frac (232608744660317839845001608628852139404236114158729) (1617105611215959664353206521465156195707780357061875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1617105611215959664353206521465156195707780357061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1617105611215959664353206521465156195707780357061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232608744660317839845001608628852139404236114158729 : Int) * 1617105611215959664353206521465156195707780357061875 = (232608744660317839845001608628852139404236114158729 : Int) * 1617105611215959664353206521465156195707780357061875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH4)) = q11EdgeS004G004082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 3 2 q11EdgeS004G004082P02LogH4 q11EdgeS004G004082P02LogH3 q11EdgeS004G004082P02LogH4_exact hBridge32
theorem q11EdgeS004G004082P02LogH2_exact : hsum (q11EdgeS004G004082P02LogY ^ 2) 2 4 = q11EdgeS004G004082P02LogH2 := by
  have hBridge1 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt2 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge6 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge8 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogH2 = N3.frac (1315412225539383856681954169468495832788299318277883721467055784782739848736) (6535667941382789418899809455694213792396188745960210235516455834528389046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P02LogH3 = N3.frac (232608744660317839845001608628852139404236114158729) (1617105611215959664353206521465156195707780357061875) := rfl
  have hInt19 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1617105611215959664353206521465156195707780357061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35590395687468222185209 : Int) * (232608744660317839845001608628852139404236114158729 : Int) * (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) = (8278637262825972901992278329653074309061569085841674363764617877062039361 : Int) * 4041583861964579086860025 * 1617105611215959664353206521465156195707780357061875 := rfl
  have hBridge23 : ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH3) = N3.frac (8278637262825972901992278329653074309061569085841674363764617877062039361) (6535667941382789418899809455694213792396188745960210235516455834528389046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6535667941382789418899809455694213792396188745960210235516455834528389046875 + (8278637262825972901992278329653074309061569085841674363764617877062039361 : Int) * 5) * (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) = (1315412225539383856681954169468495832788299318277883721467055784782739848736 : Int) * 5 * 6535667941382789418899809455694213792396188745960210235516455834528389046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH3)) = N3.frac (1315412225539383856681954169468495832788299318277883721467055784782739848736) (6535667941382789418899809455694213792396188745960210235516455834528389046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1315412225539383856681954169468495832788299318277883721467055784782739848736 : Int) * 6535667941382789418899809455694213792396188745960210235516455834528389046875 = (1315412225539383856681954169468495832788299318277883721467055784782739848736 : Int) * 6535667941382789418899809455694213792396188745960210235516455834528389046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH3)) = q11EdgeS004G004082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 2 3 q11EdgeS004G004082P02LogH3 q11EdgeS004G004082P02LogH2 q11EdgeS004G004082P02LogH3_exact hBridge32
theorem q11EdgeS004G004082P02LogH1_exact : hsum (q11EdgeS004G004082P02LogY ^ 2) 1 5 = q11EdgeS004G004082P02LogH1 := by
  have hBridge1 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt2 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge6 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge8 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogH1 = N3.frac (8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449) (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P02LogH2 = N3.frac (1315412225539383856681954169468495832788299318277883721467055784782739848736) (6535667941382789418899809455694213792396188745960210235516455834528389046875) := rfl
  have hInt19 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6535667941382789418899809455694213792396188745960210235516455834528389046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35590395687468222185209 : Int) * (1315412225539383856681954169468495832788299318277883721467055784782739848736 : Int) * (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) = (46816041599079863648183532071850303826991089070212680846279447226081338507351245662913332036545824 : Int) * 4041583861964579086860025 * 6535667941382789418899809455694213792396188745960210235516455834528389046875 := rfl
  have hBridge23 : ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH2) = N3.frac (46816041599079863648183532071850303826991089070212680846279447226081338507351245662913332036545824) (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 + (46816041599079863648183532071850303826991089070212680846279447226081338507351245662913332036545824 : Int) * 3) * (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) = (8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449 : Int) * 3 * 26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH2)) = N3.frac (8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449) (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449 : Int) * 26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 = (8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449 : Int) * 26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH2)) = q11EdgeS004G004082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 1 4 q11EdgeS004G004082P02LogH2 q11EdgeS004G004082P02LogH1 q11EdgeS004G004082P02LogH2_exact hBridge32
theorem q11EdgeS004G004082P02LogH0_exact : hsum (q11EdgeS004G004082P02LogY ^ 2) 0 6 = q11EdgeS004G004082P02LogH0 := by
  have hBridge1 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt2 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge6 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge8 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P02LogH0 = N3.frac (107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716) (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P02LogH1 = N3.frac (8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449) (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875) := rfl
  have hInt19 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35590395687468222185209 : Int) * (8851632734616394648150313094475020908750001694428259461945491083338068416110008966113705480799436449 : Int) * (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) = (315033111505143878506688390365817479967003502021183108267389398806686696133117759548992726592882866319104347589406503282841 : Int) * 4041583861964579086860025 * 26414450079051944353506388687209511814769031816074140343297634908335961232807973161352376446288671875 := rfl
  have hBridge23 : ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH1) = N3.frac (315033111505143878506688390365817479967003502021183108267389398806686696133117759548992726592882866319104347589406503282841) (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 + (315033111505143878506688390365817479967003502021183108267389398806686696133117759548992726592882866319104347589406503282841 : Int) * 1) * (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) = (107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716 : Int) * 1 * 106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH1)) = N3.frac (107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716) (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716 : Int) * 106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 = (107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716 : Int) * 106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P02LogY ^ 2) * q11EdgeS004G004082P02LogH1)) = q11EdgeS004G004082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 0 5 q11EdgeS004G004082P02LogH1 q11EdgeS004G004082P02LogH0 q11EdgeS004G004082P02LogH1_exact hBridge32
theorem q11EdgeS004G004082P02LogP0_exact : (q11EdgeS004G004082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P02LogP0 := by
  have hBridge1 : q11EdgeS004G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P02LogP1_exact : (q11EdgeS004G004082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P02LogP1 := by
  have hBridge1 : q11EdgeS004G004082P02LogP1 = N3.frac (35590395687468222185209) (4041583861964579086860025) := rfl
  have hBridge2 : q11EdgeS004G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt4 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge8 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge10 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35590395687468222185209 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 1 * 4041583861964579086860025 := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogP0 * (q11EdgeS004G004082P02LogY ^ 2)) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35590395687468222185209 : Int) * 4041583861964579086860025 = (35590395687468222185209 : Int) * 4041583861964579086860025 := rfl
  have hBridge19 : (q11EdgeS004G004082P02LogP0 * (q11EdgeS004G004082P02LogY ^ 2)) = q11EdgeS004G004082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 0 q11EdgeS004G004082P02LogP0 q11EdgeS004G004082P02LogP1 q11EdgeS004G004082P02LogP0_exact hBridge19
theorem q11EdgeS004G004082P02LogP2_exact : (q11EdgeS004G004082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P02LogP2 := by
  have hBridge1 : q11EdgeS004G004082P02LogP2 = N3.frac (1266676265190556627651259449601887891098373681) (16334400113292521862153601226920769653613943000625) := rfl
  have hBridge2 : q11EdgeS004G004082P02LogP1 = N3.frac (35590395687468222185209) (4041583861964579086860025) := rfl
  have hBridge3 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt4 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge8 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge10 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge9.trans hBridge8
  have hInt11 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16334400113292521862153601226920769653613943000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35590395687468222185209 : Int) * (35590395687468222185209 : Int) * (16334400113292521862153601226920769653613943000625 : Int) = (1266676265190556627651259449601887891098373681 : Int) * 4041583861964579086860025 * 4041583861964579086860025 := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogP1 * (q11EdgeS004G004082P02LogY ^ 2)) = N3.frac (1266676265190556627651259449601887891098373681) (16334400113292521862153601226920769653613943000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16334400113292521862153601226920769653613943000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16334400113292521862153601226920769653613943000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1266676265190556627651259449601887891098373681 : Int) * 16334400113292521862153601226920769653613943000625 = (1266676265190556627651259449601887891098373681 : Int) * 16334400113292521862153601226920769653613943000625 := rfl
  have hBridge19 : (q11EdgeS004G004082P02LogP1 * (q11EdgeS004G004082P02LogY ^ 2)) = q11EdgeS004G004082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 1 q11EdgeS004G004082P02LogP1 q11EdgeS004G004082P02LogP2 q11EdgeS004G004082P02LogP1_exact hBridge19
theorem q11EdgeS004G004082P02LogP3_exact : (q11EdgeS004G004082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P02LogP3 := by
  have hBridge1 : q11EdgeS004G004082P02LogP3 = N3.frac (45081509486056340762728546460218955119078690902438630991103873084329) (66016847892755448675755651067618321135315037837981921570873291257862515625) := rfl
  have hBridge2 : q11EdgeS004G004082P02LogP2 = N3.frac (1266676265190556627651259449601887891098373681) (16334400113292521862153601226920769653613943000625) := rfl
  have hBridge3 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt4 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge8 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge10 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge9.trans hBridge8
  have hInt11 : (16334400113292521862153601226920769653613943000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66016847892755448675755651067618321135315037837981921570873291257862515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266676265190556627651259449601887891098373681 : Int) * (35590395687468222185209 : Int) * (66016847892755448675755651067618321135315037837981921570873291257862515625 : Int) = (45081509486056340762728546460218955119078690902438630991103873084329 : Int) * 16334400113292521862153601226920769653613943000625 * 4041583861964579086860025 := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogP2 * (q11EdgeS004G004082P02LogY ^ 2)) = N3.frac (45081509486056340762728546460218955119078690902438630991103873084329) (66016847892755448675755651067618321135315037837981921570873291257862515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66016847892755448675755651067618321135315037837981921570873291257862515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66016847892755448675755651067618321135315037837981921570873291257862515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45081509486056340762728546460218955119078690902438630991103873084329 : Int) * 66016847892755448675755651067618321135315037837981921570873291257862515625 = (45081509486056340762728546460218955119078690902438630991103873084329 : Int) * 66016847892755448675755651067618321135315037837981921570873291257862515625 := rfl
  have hBridge19 : (q11EdgeS004G004082P02LogP2 * (q11EdgeS004G004082P02LogY ^ 2)) = q11EdgeS004G004082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 2 q11EdgeS004G004082P02LogP2 q11EdgeS004G004082P02LogP3 q11EdgeS004G004082P02LogP2_exact hBridge19
theorem q11EdgeS004G004082P02LogP4_exact : (q11EdgeS004G004082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P02LogP4 := by
  have hBridge1 : q11EdgeS004G004082P02LogP4 = N3.frac (1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761) (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625) := rfl
  have hBridge2 : q11EdgeS004G004082P02LogP3 = N3.frac (45081509486056340762728546460218955119078690902438630991103873084329) (66016847892755448675755651067618321135315037837981921570873291257862515625) := rfl
  have hBridge3 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt4 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge8 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge10 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge9.trans hBridge8
  have hInt11 : (66016847892755448675755651067618321135315037837981921570873291257862515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45081509486056340762728546460218955119078690902438630991103873084329 : Int) * (35590395687468222185209 : Int) * (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 : Int) = (1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761 : Int) * 66016847892755448675755651067618321135315037837981921570873291257862515625 * 4041583861964579086860025 := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogP3 * (q11EdgeS004G004082P02LogY ^ 2)) = N3.frac (1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761) (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761 : Int) * 266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 = (1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761 : Int) * 266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 := rfl
  have hBridge19 : (q11EdgeS004G004082P02LogP3 * (q11EdgeS004G004082P02LogY ^ 2)) = q11EdgeS004G004082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 3 q11EdgeS004G004082P02LogP3 q11EdgeS004G004082P02LogP4 q11EdgeS004G004082P02LogP3_exact hBridge19
theorem q11EdgeS004G004082P02LogP5_exact : (q11EdgeS004G004082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P02LogP5 := by
  have hBridge1 : q11EdgeS004G004082P02LogP5 = N3.frac (57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049) (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625) := rfl
  have hBridge2 : q11EdgeS004G004082P02LogP4 = N3.frac (1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761) (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625) := rfl
  have hBridge3 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt4 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge8 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge10 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge9.trans hBridge8
  have hInt11 : (266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1604468760797097339804897912677170919150592813062215711669134704019171273783670923113489761 : Int) * (35590395687468222185209 : Int) * (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 : Int) = (57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049 : Int) * 266812627061130751045519077648580927421909412283577175184824595033696578109171446074266428750390625 * 4041583861964579086860025 := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogP4 * (q11EdgeS004G004082P02LogY ^ 2)) = N3.frac (57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049) (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049 : Int) * 1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 = (57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049 : Int) * 1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 := rfl
  have hBridge19 : (q11EdgeS004G004082P02LogP4 * (q11EdgeS004G004082P02LogY ^ 2)) = q11EdgeS004G004082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 4 q11EdgeS004G004082P02LogP4 q11EdgeS004G004082P02LogP5 q11EdgeS004G004082P02LogP4_exact hBridge19
theorem q11EdgeS004G004082P02LogP6_exact : (q11EdgeS004G004082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P02LogP6 := by
  have hBridge1 : q11EdgeS004G004082P02LogP6 = N3.frac (2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241) (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625) := rfl
  have hBridge2 : q11EdgeS004G004082P02LogP5 = N3.frac (57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049) (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625) := rfl
  have hBridge3 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hInt4 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge8 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge10 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge9.trans hBridge8
  have hInt11 : (1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57103678064950495713991405321928616622693951988635356960332568420334990199698691601845885014575013208801267145049 : Int) * (35590395687468222185209 : Int) * (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 : Int) = (2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241 : Int) * 1078345607698639784009728676150339816302555183413679195956274462153472290293205169393514107111639520320260021591523447265625 * 4041583861964579086860025 := rfl
  have hBridge15 : (q11EdgeS004G004082P02LogP5 * (q11EdgeS004G004082P02LogY ^ 2)) = N3.frac (2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241) (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241 : Int) * 4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 = (2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241 : Int) * 4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 := rfl
  have hBridge19 : (q11EdgeS004G004082P02LogP5 * (q11EdgeS004G004082P02LogY ^ 2)) = q11EdgeS004G004082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02LogY ^ 2) 5 q11EdgeS004G004082P02LogP5 q11EdgeS004G004082P02LogP6 q11EdgeS004G004082P02LogP5_exact hBridge19
def q11EdgeS004G004082P02LogPositive : QI := ⟨((164660029215 : Rat) / 137438953472), ((1317280233723 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P02LogPositive_exact : logPos q11EdgeS004G004082P02LogArgument q11EdgeS004G004082P02LogK = q11EdgeS004G004082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P02LogArgument q11EdgeS004G004082P02LogK q11EdgeS004G004082P02LogDown q11EdgeS004G004082P02LogUp q11EdgeS004G004082P02LogY q11EdgeS004G004082P02LogH0 q11EdgeS004G004082P02LogP6 q11EdgeS004G004082P02LogPositive
    q11EdgeS004G004082P02LogDown_exact q11EdgeS004G004082P02LogUp_exact q11EdgeS004G004082P02LogY_exact q11EdgeS004G004082P02LogH0_exact q11EdgeS004G004082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P02LogDown = N3.frac (910857458229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P02LogUp = N3.frac (455428729115) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G004082P02LogY = N3.frac (-188654169547) (2010369086005) := rfl
  have hBridge7 : q11EdgeS004G004082P02LogH0 = N3.frac (107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716) (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875) := rfl
  have hBridge8 : q11EdgeS004G004082P02LogP6 = N3.frac (2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241) (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (910857458229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910857458228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2010369086005 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010369086004 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-188654169547 : Int) * 1 < (0 : Int) * 2010369086005 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188654169546 rfl
  have hBridge16 : q11EdgeS004G004082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082P02LogY) = N3.frac (188654169547) (2010369086005) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-188654169547) (2010369086005))
  have hInt18 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-188654169547 : Int) * (107071248273670482495469827329249459293919966659975423507938561152000443435160429529506889330645195378024846485150227782579716 : Int) * (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 : Int) = (-20199437425429962260709660464395041685893252296519590845319770816028719294035938773604938139088104031746840146788178089860463595307108652 : Int) * 2010369086005 * 106756215162165338616963138938883641813952963157954240399671171753193756739027311769957896604052312511705742137560821279296875 := rfl
  have hBridge22 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0) = N3.frac (-20199437425429962260709660464395041685893252296519590845319770816028719294035938773604938139088104031746840146788178089860463595307108652) (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20199437425429962260709660464395041685893252296519590845319770816028719294035938773604938139088104031746840146788178089860463595307108652 : Int) * (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 : Int) = (-40398874850859924521419320928790083371786504593039181690639541632057438588071877547209876278176208063493680293576356179720927190614217304 : Int) * 1 * 214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) = N3.frac (-40398874850859924521419320928790083371786504593039181690639541632057438588071877547209876278176208063493680293576356179720927190614217304) (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8761639213008345486973394897422095459643922065871069089372280606241601769476084317385427937810996929813694098521409844738593737845477308305378812431153564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188654169547 : Int) * (2032342497541387837454794059260249928045481584178701045037272651162569501415684336628985427936622939104057508138361701297726019545380241 : Int) * (8761639213008345486973394897422095459643922065871069089372280606241601769476084317385427937810996929813694098521409844738593737845477308305378812431153564453125 : Int) = (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827 : Int) * 2010369086005 * 4358224205695209524299717992082473193026163405651343303805669388273996480731157808393484294141712398149652773028495316244358157258420714453369140625 := rfl
  have hBridge32 : ((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) = N3.frac (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827) (8761639213008345486973394897422095459643922065871069089372280606241601769476084317385427937810996929813694098521409844738593737845477308305378812431153564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2010369086005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-188654169547 : Int) * (-188654169547 : Int) * (4041583861964579086860025 : Int) = (35590395687468222185209 : Int) * 2010369086005 * 2010369086005 := rfl
  have hBridge37 : (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) = N3.frac (35590395687468222185209) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082P02LogY ^ 2) = (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogY) := pow_two q11EdgeS004G004082P02LogY
  have hBridge39 : (q11EdgeS004G004082P02LogY ^ 2) = N3.frac (35590395687468222185209) (4041583861964579086860025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4041583861964579086860025 - (35590395687468222185209 : Int) * 1) * (4041583861964579086860025 : Int) = (4005993466277110864674816 : Int) * 1 * 4041583861964579086860025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2)) = N3.frac (4005993466277110864674816) (4041583861964579086860025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8761639213008345486973394897422095459643922065871069089372280606241601769476084317385427937810996929813694098521409844738593737845477308305378812431153564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4041583861964579086860025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8684483766749653551476667947378985095843356122384094954555431190526817610817193108395702705761107840602156731654109090260807070169081499514504950579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4005993466277110864674816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827 : Int) * 4041583861964579086860025 * (8684483766749653551476667947378985095843356122384094954555431190526817610817193108395702705761107840602156731654109090260807070169081499514504950579200000000000 : Int) = (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827 : Int) * 8761639213008345486973394897422095459643922065871069089372280606241601769476084317385427937810996929813694098521409844738593737845477308305378812431153564453125 * (4005993466277110864674816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))) = N3.frac (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827) (8684483766749653551476667947378985095843356122384094954555431190526817610817193108395702705761107840602156731654109090260807070169081499514504950579200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8684483766749653551476667947378985095843356122384094954555431190526817610817193108395702705761107840602156731654109090260807070169081499514504950579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827 : Int) * (4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 : Int) = (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827 : Int) * 1 * 8684483766749653551476667947378985095843356122384094954555431190526817610817193108395702705761107840602156731654109090260807070169081499514504950579200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2)))) = N3.frac (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827) (4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G004082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G004082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((455428729115 : Int) * 1099511627776 - (910857458229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G004082P02LogUp - q11EdgeS004G004082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (910857458229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (910857458229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (910857458229 : Int) = (1 : Int) * 1099511627776 * (910857458229 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082P02LogUp - q11EdgeS004G004082P02LogDown) / q11EdgeS004G004082P02LogDown) = N3.frac (1) (910857458229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28658796430273856719873004226350650816283075203867513350032922928738498115696737257705818929011655873987117214458559997860663331557968948397866336911360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40398874850859924521419320928790083371786504593039181690639541632057438588071877547209876278176208063493680293576356179720927190614217304 : Int) * 4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 - (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827 : Int) * 214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375) * (28658796430273856719873004226350650816283075203867513350032922928738498115696737257705818929011655873987117214458559997860663331557968948397866336911360000000000 : Int) = (-5394587623252248813777332681162573764865943736810604084652564672705315060486142365291672337427829403896042870881610727498612923983044749356981036654208715631327 : Int) * 214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 * 4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) = N3.frac (-5394587623252248813777332681162573764865943736810604084652564672705315060486142365291672337427829403896042870881610727498612923983044749356981036654208715631327) (28658796430273856719873004226350650816283075203867513350032922928738498115696737257705818929011655873987117214458559997860663331557968948397866336911360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28658796430273856719873004226350650816283075203867513350032922928738498115696737257705818929011655873987117214458559997860663331557968948397866336911360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5394587623252248813777332681162573764865943736810604084652564672705315060486142365291672337427829403896042870881610727498612923983044749356981036654208715631327 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 28658796430273856719873004226350650816283075203867513350032922928738498115696737257705818929011655873987117214458559997860663331557968948397866336911360000000000) * (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 : Int) = (1676510755103478968836315064853218990869883170600228525073365841476400063726252749180426415998493320508143693793929944897506238606800468327455960410415635604841439775613 : Int) * 28658796430273856719873004226350650816283075203867513350032922928738498115696737257705818929011655873987117214458559997860663331557968948397866336911360000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) + ((q11EdgeS004G004082P02LogK : Rat) * L2.lo)) = N3.frac (1676510755103478968836315064853218990869883170600228525073365841476400063726252749180426415998493320508143693793929944897506238606800468327455960410415635604841439775613) (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40398874850859924521419320928790083371786504593039181690639541632057438588071877547209876278176208063493680293576356179720927190614217304 : Int) * 4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 + (383409886108746411736880395403651555323086833108914819696687717666889573380245769367436839356548014324346321415972820731432574416867599846197720827 : Int) * 214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375) * (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 : Int) = (-26972938116235939016403486142638234718233077681401696692277634985426593913064697114615265466360896188082682185462646780279610413746949196873391921681194528582053 : Int) * 214619394700915454652075516417339332548562418799917904717900979460015506175110646075702435413220940883364498684598363255357213422802734375 * 4342241883374826775738333973689492547921678061192047477277715595263408805408596554197851352880553920301078365827054545130403535084540749757252475289600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) = N3.frac (-26972938116235939016403486142638234718233077681401696692277634985426593913064697114615265466360896188082682185462646780279610413746949196873391921681194528582053) (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (910857458229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26972938116235939016403486142638234718233077681401696692277634985426593913064697114615265466360896188082682185462646780279610413746949196873391921681194528582053 : Int) * 910857458229 + (1 : Int) * 143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000) * (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 : Int) = (-26972938116078621336390217222490328943037807960547417196502009945512229529056652854148067808918494447226816809528114535407455108944493759484825741021994528582053 : Int) * 143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 * 910857458229 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) + ((q11EdgeS004G004082P02LogUp - q11EdgeS004G004082P02LogDown) / q11EdgeS004G004082P02LogDown)) = N3.frac (-26972938116078621336390217222490328943037807960547417196502009945512229529056652854148067808918494447226816809528114535407455108944493759484825741021994528582053) (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26972938116078621336390217222490328943037807960547417196502009945512229529056652854148067808918494447226816809528114535407455108944493759484825741021994528582053 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000) * (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 : Int) = (1676510755105262393961149382701122100718424584328442487328479554074574096019947946461653748609602890281878613072934394710255073402848472109474379117101463134710196253827 : Int) * 143293982151369283599365021131753254081415376019337566750164614643692490578483686288529094645058279369935586072292799989303316657789844741989331684556800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) + ((q11EdgeS004G004082P02LogUp - q11EdgeS004G004082P02LogDown) / q11EdgeS004G004082P02LogDown)) + ((q11EdgeS004G004082P02LogK : Rat) * L2.hi)) = N3.frac (1676510755105262393961149382701122100718424584328442487328479554074574096019947946461653748609602890281878613072934394710255073402848472109474379117101463134710196253827) (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1317280233720 : Int) * 1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 ≤ (1676510755103478968836315064853218990869883170600228525073365841476400063726252749180426415998493320508143693793929944897506238606800468327455960410415635604841439775613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378717398528071036198883132149623692360317402479258271620865864895727107564476413480905411682872217170133113551772364922612936282306130258895065560873754063721818226688 rfl
  have hInt115 : (1676510755103478968836315064853218990869883170600228525073365841476400063726252749180426415998493320508143693793929944897506238606800468327455960410415635604841439775613 : Int) * 1099511627776 < ((1317280233720 : Int)+1) * 1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20637895918894623951165902340154179528504628959585153673710449984082370741028335430511528210275042301894094185462009972927265453922822299594501671126245936278181773311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) + ((q11EdgeS004G004082P02LogK : Rat) * L2.lo))) = N3.frac (1317280233720) 1099511627776 := root129_rdn_cert (1317280233720 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1317280233723 : Int)-1) * 1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 < (1676510755105262393961149382701122100718424584328442487328479554074574096019947946461653748609602890281878613072934394710255073402848472109474379117101463134710196253827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540903471657336535153302561072374576239479835932273339828681687710505415629181042001722975306906805816225612440073358781582143012324056143578852692463449069742039498751 rfl
  have hInt119 : (1676510755105262393961149382701122100718424584328442487328479554074574096019947946461653748609602890281878613072934394710255073402848472109474379117101463134710196253827 : Int) * 1099511627776 ≤ (1317280233723 : Int) * 1399355294446965660150049034489777871888822031438843425294576314879809478305504748911416939893147259472027207737234374895540201736228952558489567232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 858451822789629124996746473417403295649342195506570085465894627169304062676323706909693964586240453655801595297161016113958058723904896414910714539536550930257960501248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) + ((q11EdgeS004G004082P02LogUp - q11EdgeS004G004082P02LogDown) / q11EdgeS004G004082P02LogDown)) + ((q11EdgeS004G004082P02LogK : Rat) * L2.hi))) = N3.frac (1317280233723) 1099511627776 := root129_rup_cert (1317280233723 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082P02LogPositive.lo = N3.frac (164660029215) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G004082P02LogPositive.hi = N3.frac (1317280233723) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1317280233720 : Int) * 137438953472 = (164660029215 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) + ((q11EdgeS004G004082P02LogK : Rat) * L2.lo))) = q11EdgeS004G004082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1317280233723 : Int) * 1099511627776 = (1317280233723 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082P02LogY * q11EdgeS004G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P02LogY) * q11EdgeS004G004082P02LogP6) / ((1 : Rat) - (q11EdgeS004G004082P02LogY ^ 2))))) + ((q11EdgeS004G004082P02LogUp - q11EdgeS004G004082P02LogDown) / q11EdgeS004G004082P02LogDown)) + ((q11EdgeS004G004082P02LogK : Rat) * L2.hi))) = q11EdgeS004G004082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082P02LogValue : QI := ⟨((164660029215 : Rat) / 137438953472), ((1317280233723 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P02LogValue_exact : logI q11EdgeS004G004082P02LogArgument = q11EdgeS004G004082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P02LogArgument q11EdgeS004G004082P02LogK q11EdgeS004G004082P02LogPositive q11EdgeS004G004082P02LogValue q11EdgeS004G004082P02LogK_exact q11EdgeS004G004082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P02LogArgument = N3.frac (376348148137158823089227011639590169737001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (376348148137158823089227011639590169737001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376348148137158823089227011639590169737000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P02LogPositive.lo = N3.frac (164660029215) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G004082P02LogPositive.hi = N3.frac (1317280233723) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082P02LogValue.lo = N3.frac (164660029215) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G004082P02LogValue.hi = N3.frac (1317280233723) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (164660029215 : Int) * 137438953472 = (164660029215 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G004082P02LogPositive.lo = q11EdgeS004G004082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1317280233723 : Int) * 1099511627776 = (1317280233723 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082P02LogPositive.hi = q11EdgeS004G004082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P02AtanMagnitude : Rat := ((579815206414096412749 : Rat) / 200405774737500000000)
def q11EdgeS004G004082P02AtanReduced : Rat := ((200405774737500000000 : Rat) / 579815206414096412749)
def q11EdgeS004G004082P02AtanRatio : Rat := ((221807892535903587251 : Rat) / 2519666600393885650996)
def q11EdgeS004G004082P02AtanDown : Rat := ((48395362493 : Rat) / 549755813888)
def q11EdgeS004G004082P02AtanUp : Rat := ((96790724987 : Rat) / 1099511627776)
def q11EdgeS004G004082P02AtanIndex : Nat := 1
theorem q11EdgeS004G004082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P02AtanArgument = q11EdgeS004G004082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P02AtanArgument = N3.frac (579815206414096412749) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (579815206414096412749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579815206414096412749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P02AtanMagnitude = N3.frac (579815206414096412749) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (579815206414096412749 : Int) * 200405774737500000000 = (579815206414096412749 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082P02AtanArgument = q11EdgeS004G004082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P02AtanMagnitude = q11EdgeS004G004082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P02AtanMagnitude = N3.frac (579815206414096412749) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (1 : Int) * 200405774737500000000 < (579815206414096412749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379409431676596412748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200405774737500000000 * (579815206414096412749 : Int) = (200405774737500000000 : Int) * 1 * (579815206414096412749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P02AtanMagnitude) = N3.frac (200405774737500000000) (579815206414096412749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P02AtanReduced = N3.frac (200405774737500000000) (579815206414096412749) := rfl
  have hInt14 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200405774737500000000 : Int) * 579815206414096412749 = (200405774737500000000 : Int) * 579815206414096412749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P02AtanMagnitude) = q11EdgeS004G004082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P02AtanIndex_exact : atIdx q11EdgeS004G004082P02AtanReduced = q11EdgeS004G004082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P02AtanReduced = N3.frac (200405774737500000000) (579815206414096412749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (579815206414096412749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579815206414096412748 rfl
  have hInt12 : (1 : Int) * 579815206414096412749 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023430991485903587251 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (579815206414096412749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579815206414096412748 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (200405774737500000000 : Int) * 8 < (3 : Int) * 579815206414096412749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136199421342289238246 rfl
  have hBridge25 : q11EdgeS004G004082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082P02AtanIndex]
theorem q11EdgeS004G004082P02AtanRatio_exact : (q11EdgeS004G004082P02AtanReduced - (q11EdgeS004G004082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P02AtanReduced * ((q11EdgeS004G004082P02AtanIndex : Rat) / 4)) = q11EdgeS004G004082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P02AtanReduced = N3.frac (200405774737500000000) (579815206414096412749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2319260825656385650996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200405774737500000000 : Int) * 4 - (1 : Int) * 579815206414096412749) * (2319260825656385650996 : Int) = (221807892535903587251 : Int) * 579815206414096412749 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082P02AtanReduced - ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (221807892535903587251) (2319260825656385650996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200405774737500000000 : Int) * (1 : Int) * (579815206414096412749 : Int) = (50101443684375000000 : Int) * 579815206414096412749 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082P02AtanReduced * ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (50101443684375000000) (579815206414096412749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 579815206414096412749 + (50101443684375000000 : Int) * 1) * (579815206414096412749 : Int) = (629916650098471412749 : Int) * 1 * 579815206414096412749 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P02AtanReduced * ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (629916650098471412749) (579815206414096412749) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2319260825656385650996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (579815206414096412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2519666600393885650996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (629916650098471412749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221807892535903587251 : Int) * 579815206414096412749 * (2519666600393885650996 : Int) = (221807892535903587251 : Int) * 2319260825656385650996 * (629916650098471412749 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P02AtanReduced - ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P02AtanReduced * ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221807892535903587251) (2519666600393885650996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P02AtanRatio = N3.frac (221807892535903587251) (2519666600393885650996) := rfl
  have hInt35 : (2519666600393885650996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2519666600393885650996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221807892535903587251 : Int) * 2519666600393885650996 = (221807892535903587251 : Int) * 2519666600393885650996 := rfl
  have hBridge38 : ((q11EdgeS004G004082P02AtanReduced - ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P02AtanReduced * ((q11EdgeS004G004082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P02AtanDown_exact : rdn q11EdgeS004G004082P02AtanRatio = q11EdgeS004G004082P02AtanDown := by
  have hBridge1 : q11EdgeS004G004082P02AtanRatio = N3.frac (221807892535903587251) (2519666600393885650996) := rfl
  have hInt2 : 0 < (2519666600393885650996 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96790724986 : Int) * 2519666600393885650996 ≤ (221807892535903587251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581288419859238097720 rfl
  have hInt4 : (221807892535903587251 : Int) * 1099511627776 < ((96790724986 : Int)+1) * 2519666600393885650996 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938378180534647553275 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P02AtanRatio) = N3.frac (96790724986) 1099511627776 := root129_rdn_cert (96790724986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96790724986 : Int) * 549755813888 = (48395362493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P02AtanRatio) = q11EdgeS004G004082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P02AtanUp_exact : rup q11EdgeS004G004082P02AtanRatio = q11EdgeS004G004082P02AtanUp := by
  have hBridge1 : q11EdgeS004G004082P02AtanRatio = N3.frac (221807892535903587251) (2519666600393885650996) := rfl
  have hInt2 : 0 < (2519666600393885650996 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96790724987 : Int)-1) * 2519666600393885650996 < (221807892535903587251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581288419859238097719 rfl
  have hInt4 : (221807892535903587251 : Int) * 1099511627776 ≤ (96790724987 : Int) * 2519666600393885650996 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1938378180534647553276 rfl
  have hBridge5 : (rup q11EdgeS004G004082P02AtanRatio) = N3.frac (96790724987) 1099511627776 := root129_rup_cert (96790724987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P02AtanUp = N3.frac (96790724987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96790724987 : Int) * 1099511627776 = (96790724987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P02AtanRatio) = q11EdgeS004G004082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P02AtanH0 : Rat := ((8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G004082P02AtanH1 : Rat := ((9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G004082P02AtanH2 : Rat := ((19026376073924466916758060937606753572709206168040302168992968214741971837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G004082P02AtanH3 : Rat := ((8988881773565625332004246164725872476750172210415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G004082P02AtanH4 : Rat := ((3303467003942770389866543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G004082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P02AtanP1 : Rat := ((2342111110828871175049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G004082P02AtanP2 : Rat := ((5485484455468048876369062813607110000152401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G004082P02AtanP3 : Rat := ((12847614091430777469683824061468460729254455407322429185948642649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G004082P02AtanP4 : Rat := ((30090539711181596696224491564591071012922704675599888651784485635813074342243226064801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G004082P02AtanP5 : Rat := ((70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G004082P02AtanP6 : Rat := ((165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G004082P02AtanH6_exact : hsum (-q11EdgeS004G004082P02AtanDown ^ 2) 6 0 = q11EdgeS004G004082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge8 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (-2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P02AtanH5_exact : hsum (-q11EdgeS004G004082P02AtanDown ^ 2) 5 1 = q11EdgeS004G004082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge8 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (-2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2342111110828871175049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH6)) = q11EdgeS004G004082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P02AtanDown ^ 2) 5 0 q11EdgeS004G004082P02AtanH6 q11EdgeS004G004082P02AtanH5 q11EdgeS004G004082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6919a7b01d3eb9d1 : q11EdgeS004G004082P02AtanH4 = N3.frac (3303467003942770389866543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanH4_exact : hsum (-q11EdgeS004G004082P02AtanDown ^ 2) 4 2 = q11EdgeS004G004082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge8 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (-2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P02AtanH4 = N3.frac (3303467003942770389866543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6919a7b01d3eb9d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2342111110828871175049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2342111110828871175049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH5) = N3.frac (-2342111110828871175049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2342111110828871175049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303467003942770389866543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH5)) = N3.frac (3303467003942770389866543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303467003942770389866543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303467003942770389866543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH5)) = q11EdgeS004G004082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P02AtanDown ^ 2) 4 1 q11EdgeS004G004082P02AtanH5 q11EdgeS004G004082P02AtanH4 q11EdgeS004G004082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f07445a3d06896c : q11EdgeS004G004082P02AtanH3 = N3.frac (8988881773565625332004246164725872476750172210415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanH3_exact : hsum (-q11EdgeS004G004082P02AtanDown ^ 2) 3 3 = q11EdgeS004G004082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge8 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (-2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P02AtanH3 = N3.frac (8988881773565625332004246164725872476750172210415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f07445a3d06896c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P02AtanH4 = N3.frac (3303467003942770389866543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6919a7b01d3eb9d1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2342111110828871175049 : Int) * (3303467003942770389866543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7737086774190924911579105386589815338701485607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH4) = N3.frac (-7737086774190924911579105386589815338701485607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7737086774190924911579105386589815338701485607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8988881773565625332004246164725872476750172210415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH4)) = N3.frac (8988881773565625332004246164725872476750172210415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8988881773565625332004246164725872476750172210415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8988881773565625332004246164725872476750172210415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH4)) = q11EdgeS004G004082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P02AtanDown ^ 2) 3 2 q11EdgeS004G004082P02AtanH4 q11EdgeS004G004082P02AtanH3 q11EdgeS004G004082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_384fc241b53a3a56 : q11EdgeS004G004082P02AtanH2 = N3.frac (19026376073924466916758060937606753572709206168040302168992968214741971837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanH2_exact : hsum (-q11EdgeS004G004082P02AtanDown ^ 2) 2 4 = q11EdgeS004G004082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge8 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (-2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P02AtanH2 = N3.frac (19026376073924466916758060937606753572709206168040302168992968214741971837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_384fc241b53a3a56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P02AtanH3 = N3.frac (8988881773565625332004246164725872476750172210415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f07445a3d06896c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2342111110828871175049 : Int) * (8988881773565625332004246164725872476750172210415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-21052959875795180402216462525032196297053580563201872383509786725935335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH3) = N3.frac (-21052959875795180402216462525032196297053580563201872383509786725935335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-21052959875795180402216462525032196297053580563201872383509786725935335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19026376073924466916758060937606753572709206168040302168992968214741971837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH3)) = N3.frac (19026376073924466916758060937606753572709206168040302168992968214741971837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19026376073924466916758060937606753572709206168040302168992968214741971837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19026376073924466916758060937606753572709206168040302168992968214741971837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH3)) = q11EdgeS004G004082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P02AtanDown ^ 2) 2 3 q11EdgeS004G004082P02AtanH3 q11EdgeS004G004082P02AtanH2 q11EdgeS004G004082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3756be264cbab8b : q11EdgeS004G004082P02AtanH1 = N3.frac (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanH1_exact : hsum (-q11EdgeS004G004082P02AtanDown ^ 2) 1 5 = q11EdgeS004G004082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge8 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (-2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P02AtanH1 = N3.frac (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3756be264cbab8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P02AtanH2 = N3.frac (19026376073924466916758060937606753572709206168040302168992968214741971837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_384fc241b53a3a56
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2342111110828871175049 : Int) * (19026376073924466916758060937606753572709206168040302168992968214741971837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-44561886801547089959884451886189974392671281073137377212639092176026262959916295030873455095013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH2) = N3.frac (-44561886801547089959884451886189974392671281073137377212639092176026262959916295030873455095013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-44561886801547089959884451886189974392671281073137377212639092176026262959916295030873455095013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH2)) = N3.frac (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH2)) = q11EdgeS004G004082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P02AtanDown ^ 2) 1 4 q11EdgeS004G004082P02AtanH2 q11EdgeS004G004082P02AtanH1 q11EdgeS004G004082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f10e1f42a814587 : q11EdgeS004G004082P02AtanH0 = N3.frac (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanH0_exact : hsum (-q11EdgeS004G004082P02AtanDown ^ 2) 0 6 = q11EdgeS004G004082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge8 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (-2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P02AtanH0 = N3.frac (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f10e1f42a814587
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P02AtanH1 = N3.frac (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3756be264cbab8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2342111110828871175049 : Int) * (9592410872919746445845779886495968980162499513153167112196865036865629140464458061518037523075867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-22466492085101009160988208468820080937811683370914768967595050165416027129942436515587890375264305964042737333064442483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH1) = N3.frac (-22466492085101009160988208468820080937811683370914768967595050165416027129942436515587890375264305964042737333064442483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-22466492085101009160988208468820080937811683370914768967595050165416027129942436515587890375264305964042737333064442483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH1)) = N3.frac (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P02AtanDown ^ 2)) * q11EdgeS004G004082P02AtanH1)) = q11EdgeS004G004082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P02AtanDown ^ 2) 0 5 q11EdgeS004G004082P02AtanH1 q11EdgeS004G004082P02AtanH0 q11EdgeS004G004082P02AtanH1_exact hBridge33
theorem q11EdgeS004G004082P02AtanP0_exact : (q11EdgeS004G004082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5685e6626cefd7c : q11EdgeS004G004082P02AtanP1 = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanP1_exact : (q11EdgeS004G004082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P02AtanP1 = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e5685e6626cefd7c
  have hBridge2 : q11EdgeS004G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge10 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2342111110828871175049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02AtanP0 * (q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2342111110828871175049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2342111110828871175049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P02AtanP0 * (q11EdgeS004G004082P02AtanDown ^ 2)) = q11EdgeS004G004082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02AtanDown ^ 2) 0 q11EdgeS004G004082P02AtanP0 q11EdgeS004G004082P02AtanP1 q11EdgeS004G004082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_88241a46a963c76b : q11EdgeS004G004082P02AtanP2 = N3.frac (5485484455468048876369062813607110000152401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanP2_exact : (q11EdgeS004G004082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P02AtanP2 = N3.frac (5485484455468048876369062813607110000152401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_88241a46a963c76b
  have hBridge2 : q11EdgeS004G004082P02AtanP1 = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e5685e6626cefd7c
  have hBridge3 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge10 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2342111110828871175049 : Int) * (2342111110828871175049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5485484455468048876369062813607110000152401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02AtanP1 * (q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (5485484455468048876369062813607110000152401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5485484455468048876369062813607110000152401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5485484455468048876369062813607110000152401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P02AtanP1 * (q11EdgeS004G004082P02AtanDown ^ 2)) = q11EdgeS004G004082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02AtanDown ^ 2) 1 q11EdgeS004G004082P02AtanP1 q11EdgeS004G004082P02AtanP2 q11EdgeS004G004082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6544c2777527fda5 : q11EdgeS004G004082P02AtanP3 = N3.frac (12847614091430777469683824061468460729254455407322429185948642649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanP3_exact : (q11EdgeS004G004082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P02AtanP3 = N3.frac (12847614091430777469683824061468460729254455407322429185948642649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6544c2777527fda5
  have hBridge2 : q11EdgeS004G004082P02AtanP2 = N3.frac (5485484455468048876369062813607110000152401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_88241a46a963c76b
  have hBridge3 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge10 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5485484455468048876369062813607110000152401 : Int) * (2342111110828871175049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12847614091430777469683824061468460729254455407322429185948642649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02AtanP2 * (q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (12847614091430777469683824061468460729254455407322429185948642649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12847614091430777469683824061468460729254455407322429185948642649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12847614091430777469683824061468460729254455407322429185948642649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P02AtanP2 * (q11EdgeS004G004082P02AtanDown ^ 2)) = q11EdgeS004G004082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02AtanDown ^ 2) 2 q11EdgeS004G004082P02AtanP2 q11EdgeS004G004082P02AtanP3 q11EdgeS004G004082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_424cee1bc54404a1 : q11EdgeS004G004082P02AtanP4 = N3.frac (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanP4_exact : (q11EdgeS004G004082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P02AtanP4 = N3.frac (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_424cee1bc54404a1
  have hBridge2 : q11EdgeS004G004082P02AtanP3 = N3.frac (12847614091430777469683824061468460729254455407322429185948642649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6544c2777527fda5
  have hBridge3 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge10 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12847614091430777469683824061468460729254455407322429185948642649 : Int) * (2342111110828871175049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02AtanP3 * (q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P02AtanP3 * (q11EdgeS004G004082P02AtanDown ^ 2)) = q11EdgeS004G004082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02AtanDown ^ 2) 3 q11EdgeS004G004082P02AtanP3 q11EdgeS004G004082P02AtanP4 q11EdgeS004G004082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2209f5de1577556c : q11EdgeS004G004082P02AtanP5 = N3.frac (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanP5_exact : (q11EdgeS004G004082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P02AtanP5 = N3.frac (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2209f5de1577556c
  have hBridge2 : q11EdgeS004G004082P02AtanP4 = N3.frac (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_424cee1bc54404a1
  have hBridge3 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge10 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30090539711181596696224491564591071012922704675599888651784485635813074342243226064801 : Int) * (2342111110828871175049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02AtanP4 * (q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P02AtanP4 * (q11EdgeS004G004082P02AtanDown ^ 2)) = q11EdgeS004G004082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02AtanDown ^ 2) 4 q11EdgeS004G004082P02AtanP4 q11EdgeS004G004082P02AtanP5 q11EdgeS004G004082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46a0f6977c0db2ba : q11EdgeS004G004082P02AtanP6 = N3.frac (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanP6_exact : (q11EdgeS004G004082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P02AtanP6 = N3.frac (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46a0f6977c0db2ba
  have hBridge2 : q11EdgeS004G004082P02AtanP5 = N3.frac (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2209f5de1577556c
  have hBridge3 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48395362493 : Int) * (48395362493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2342111110828871175049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P02AtanDown ^ 2) = (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanDown) := pow_two q11EdgeS004G004082P02AtanDown
  have hBridge10 : (q11EdgeS004G004082P02AtanDown ^ 2) = N3.frac (2342111110828871175049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70475387388395789858032363885353640651200409703626090014383051199051382299888246895184337606002149088350249 : Int) * (2342111110828871175049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P02AtanP5 * (q11EdgeS004G004082P02AtanDown ^ 2)) = N3.frac (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P02AtanP5 * (q11EdgeS004G004082P02AtanDown ^ 2)) = q11EdgeS004G004082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P02AtanDown ^ 2) 5 q11EdgeS004G004082P02AtanP5 q11EdgeS004G004082P02AtanP6 q11EdgeS004G004082P02AtanP5_exact hBridge19
def q11EdgeS004G004082P02AtanSeries : QI := ⟨((1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547 : Rat) / (45045 * 2 ^ 507)), ((1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G004082P02AtanShifted : QI := ⟨((598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G004082P02AtanPositive : QI := ⟨((2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G004082P02AtanValue : QI := ⟨((340302519903 : Rat) / 274877906944), ((680605039807 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9a9fdb6cf170b13b : q11EdgeS004G004082P02AtanSeries.lo = N3.frac (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_990286103781e7ff : q11EdgeS004G004082P02AtanSeries.hi = N3.frac (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanSeries_exact : atser q11EdgeS004G004082P02AtanRatio = q11EdgeS004G004082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P02AtanRatio q11EdgeS004G004082P02AtanDown q11EdgeS004G004082P02AtanUp q11EdgeS004G004082P02AtanH0 q11EdgeS004G004082P02AtanP6 q11EdgeS004G004082P02AtanSeries
    q11EdgeS004G004082P02AtanDown_exact q11EdgeS004G004082P02AtanUp_exact q11EdgeS004G004082P02AtanH0_exact q11EdgeS004G004082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P02AtanDown = N3.frac (48395362493) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G004082P02AtanUp = N3.frac (96790724987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P02AtanH0 = N3.frac (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f10e1f42a814587
  have hBridge7 : q11EdgeS004G004082P02AtanP6 = N3.frac (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46a0f6977c0db2ba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48395362493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48395362493 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48395362493 : Int) * (8715322402027338700954011724139027716476671297247502684116618495160115232917278988671639794308014586541235085797375073677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (421781186889476534528757122312280164667462536208301445536814225558661942772682842539976448394260324010794591069093922638480997396761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanH0) = N3.frac (421781186889476534528757122312280164667462536208301445536814225558661942772682842539976448394260324010794591069093922638480997396761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48395362493 : Int) * (165061187842330681660376015882161290392848337650885049851981383075352188903573262452670333910404503914649210664246545005501737201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7988196019154757868929684403300320820854533675387042069861015028219164315629440259379607065421376151209286083032532860264095251183618202093 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanP6) = N3.frac (7988196019154757868929684403300320820854533675387042069861015028219164315629440259379607065421376151209286083032532860264095251183618202093) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7988196019154757868929684403300320820854533675387042069861015028219164315629440259379607065421376151209286083032532860264095251183618202093 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7988196019154757868929684403300320820854533675387042069861015028219164315629440259379607065421376151209286083032532860264095251183618202093 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanP6) / (13 : Rat)) = N3.frac (7988196019154757868929684403300320820854533675387042069861015028219164315629440259379607065421376151209286083032532860264095251183618202093) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((421781186889476534528757122312280164667462536208301445536814225558661942772682842539976448394260324010794591069093922638480997396761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7988196019154757868929684403300320820854533675387042069861015028219164315629440259379607065421376151209286083032532860264095251183618202093 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanH0) - ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanP6) / (13 : Rat))) = N3.frac (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((421781186889476534528757122312280164667462536208301445536814225558661942772682842539976448394260324010794591069093922638480997396761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7988196019154757868929684403300320820854533675387042069861015028219164315629440259379607065421376151209286083032532860264095251183618202093 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1657182042939800069669728306665879589185253496767783227630791729518807149838932225384342816851381103702302974131755653994248151144446659037799892937044814037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanH0) + ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanP6) / (13 : Rat))) = N3.frac (1657182042939800069669728306665879589185253496767783227630791729518807149838932225384342816851381103702302974131755653994248151144446659037799892937044814037) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96790724987 : Int) * 549755813888 - (48395362493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G004082P02AtanUp - q11EdgeS004G004082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1657182042939800069669728306665879589185253496767783227630791729518807149838932225384342816851381103702302974131755653994248151144446659037799892937044814037 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanH0) + ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P02AtanUp - q11EdgeS004G004082P02AtanDown)) = N3.frac (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082P02AtanSeries.lo = N3.frac (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a9fdb6cf170b13b
  have hBridge52 : q11EdgeS004G004082P02AtanSeries.hi = N3.frac (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_990286103781e7ff
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanH0) - ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanP6) / (13 : Rat))) = q11EdgeS004G004082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanH0) + ((q11EdgeS004G004082P02AtanDown * q11EdgeS004G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P02AtanUp - q11EdgeS004G004082P02AtanDown)) = q11EdgeS004G004082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_13fa0ecd80b94f90 : q11EdgeS004G004082P02AtanShifted.lo = N3.frac (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a69d0a5aa7a1e96 : q11EdgeS004G004082P02AtanShifted.hi = N3.frac (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanShifted_exact : atanS q11EdgeS004G004082P02AtanReduced = q11EdgeS004G004082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P02AtanReduced q11EdgeS004G004082P02AtanRatio q11EdgeS004G004082P02AtanIndex q11EdgeS004G004082P02AtanSeries q11EdgeS004G004082P02AtanShifted
    q11EdgeS004G004082P02AtanIndex_exact q11EdgeS004G004082P02AtanRatio_exact q11EdgeS004G004082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P02AtanSeries.lo = N3.frac (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a9fdb6cf170b13b
  have hBridge9 : q11EdgeS004G004082P02AtanSeries.hi = N3.frac (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_990286103781e7ff
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1657182042939744711471315564193847906472338625544494705712421297317263013004786666575635504830383603025339603995027773641692735691725028857709190462904309547 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082P02AtanSeries.lo) = N3.frac (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1657182042956965494895434345491878618386429421602066138194310238489809435635602741738729577393168114006562617178739834183745680603470762317154573211900995797 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082P02AtanSeries.hi) = N3.frac (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P02AtanShifted.lo = N3.frac (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13fa0ecd80b94f90
  have hBridge21 : q11EdgeS004G004082P02AtanShifted.hi = N3.frac (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a69d0a5aa7a1e96
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082P02AtanSeries.lo) = q11EdgeS004G004082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082P02AtanSeries.hi) = q11EdgeS004G004082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d2e684809bdade34 : q11EdgeS004G004082P02AtanPositive.lo = N3.frac (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84580624e1799acd : q11EdgeS004G004082P02AtanPositive.hi = N3.frac (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P02AtanPositive_exact : atanP q11EdgeS004G004082P02AtanMagnitude = q11EdgeS004G004082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P02AtanMagnitude q11EdgeS004G004082P02AtanReduced q11EdgeS004G004082P02AtanShifted q11EdgeS004G004082P02AtanPositive
    q11EdgeS004G004082P02AtanReduced_exact q11EdgeS004G004082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P02AtanMagnitude = N3.frac (579815206414096412749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (1 : Int) * 200405774737500000000 < (579815206414096412749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379409431676596412748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P02AtanShifted.lo = N3.frac (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13fa0ecd80b94f90
  have hBridge24 : q11EdgeS004G004082P02AtanShifted.hi = N3.frac (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a69d0a5aa7a1e96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (598984486996170564952914234364470046291955205326716371538385126617062611465398950681101147434451676724564165667515606142131848700027862709161635916643289165213251705380549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P02AtanShifted.hi) = N3.frac (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (598984486994528263063316727787855930594954196977265990387409117891006231659639669595121494900090701105786839091399991170177356347780970259831344957552036401684206697439547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P02AtanShifted.lo) = N3.frac (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P02AtanPositive.lo = N3.frac (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2e684809bdade34
  have hBridge46 : q11EdgeS004G004082P02AtanPositive.hi = N3.frac (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84580624e1799acd
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P02AtanShifted.hi) = q11EdgeS004G004082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P02AtanShifted.lo) = q11EdgeS004G004082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P02AtanValue_exact : atanI q11EdgeS004G004082P02AtanArgument = q11EdgeS004G004082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P02AtanArgument q11EdgeS004G004082P02AtanMagnitude q11EdgeS004G004082P02AtanPositive q11EdgeS004G004082P02AtanValue
    q11EdgeS004G004082P02AtanMagnitude_exact q11EdgeS004G004082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P02AtanArgument = N3.frac (579815206414096412749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (579815206414096412749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579815206414096412749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P02AtanPositive.lo = N3.frac (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2e684809bdade34
  have hBridge10 : q11EdgeS004G004082P02AtanPositive.hi = N3.frac (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84580624e1799acd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1361210079612 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 767602506588836559137662259311221714776611075702548505031511613798727467188973346472249678106955007861267878500947748072540866408338929576398352457053351962030907857043456 rfl
  have hInt13 : (2228331550413558064194176662591755351282438448717708257110025801931840849738788262772097820790632228486211814068550445421616834827771465343463336248714980383551997285359931 : Int) * 1099511627776 < ((1361210079612 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1032322785558156977663413545054002941126692647002649901246257669354230868492771835714235933572980938902180494137308396930024945616922392812361212060322648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P02AtanPositive.lo) = N3.frac (1361210079612) 1099511627776 := root129_rdn_cert (1361210079612 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1361210079614 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 773407248267992059079104127137879638518746406351464683302138705343406386580654300232601480771868604119291140574126072576835110392858539064069898747752742237953751030693887 rfl
  have hInt17 : (2228331550415200366092773795629104434663444836088984761540518329271423221575936390273842265003401930015921568703065740127388569043209638517806456267932539759024840115887813 : Int) * 1099511627776 ≤ (1361210079614 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1026518043879001477721971677227345017384557316353733722975630577809551949101090881953884130908067342644157232064130072425730701632402783324689665769623257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G004082P02AtanPositive.hi) = N3.frac (1361210079614) 1099511627776 := root129_rup_cert (1361210079614 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P02AtanValue.lo = N3.frac (340302519903) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G004082P02AtanValue.hi = N3.frac (680605039807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1361210079612 : Int) * 274877906944 = (340302519903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P02AtanPositive.lo) = q11EdgeS004G004082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1361210079614 : Int) * 549755813888 = (680605039807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P02AtanPositive.hi) = q11EdgeS004G004082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P02 : EV := ⟨⟨((25474734453 : Rat) / 549755813888), ((50949468911 : Rat) / 1099511627776)⟩, ⟨((164660029215 : Rat) / 274877906944), ((1317280233723 : Rat) / 2199023255552)⟩, ⟨((340302519903 : Rat) / 274877906944), ((680605039807 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G004082P02AtU_exact : edge q11EdgeS004G004082P02U q11EdgeS004G004082Y = q11EdgeS004G004082P02 := by
  refine q11Edge082_exact q11EdgeS004G004082P02U q11EdgeS004G004082Y q11EdgeS004G004082P02LogArgument q11EdgeS004G004082P02AtanArgument q11EdgeS004G004082P02LogValue q11EdgeS004G004082P02AtanValue q11EdgeS004G004082P02
    q11EdgeS004G004082P02LogArgument_exact q11EdgeS004G004082P02AtanArgument_exact q11EdgeS004G004082P02LogValue_exact q11EdgeS004G004082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P02U = N3.frac (579815206414096412749) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (579815206414096412749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579815206414096412749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P02LogValue.lo = N3.frac (164660029215) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G004082P02LogValue.hi = N3.frac (1317280233723) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (164660029215 : Int) * (274877906944 : Int) = (164660029215 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.lo) = N3.frac (164660029215) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1317280233723 : Int) * (2199023255552 : Int) = (1317280233723 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.hi) = N3.frac (1317280233723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P02AtanValue.lo = N3.frac (340302519903) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G004082P02AtanValue.hi = N3.frac (680605039807) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((164660029215 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-110217877729 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.lo) - (1 : Rat)) = N3.frac (-110217877729) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (579815206414096412749 : Int) * (-110217877729 : Int) * (92635923447649729816266014720000 : Int) = (-63906001525963774962386798767021 : Int) * 337007526277920005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.lo) - (1 : Rat))) = N3.frac (-63906001525963774962386798767021) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (340302519903 : Int) * (578974521547810811351662592 : Int) = (426241188414276427190390625 : Int) * 67401505255584001 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.lo) = N3.frac (426241188414276427190390625) (578974521547810811351662592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-63906001525963774962386798767021 : Int) * 578974521547810811351662592 + (426241188414276427190390625 : Int) * 92635923447649729816266014720000) * (92635923447649729816266014720000 : Int) = (4292588620320453388075701232979 : Int) * 92635923447649729816266014720000 * 578974521547810811351662592 := rfl
  have hBridge57 : ((q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.lo)) = N3.frac (4292588620320453388075701232979) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1317280233723 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-881743021829 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.hi) - (1 : Rat)) = N3.frac (-881743021829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7337498886942552856733941760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (579815206414096412749 : Int) * (-881743021829 : Int) * (7337498886942552856733941760000 : Int) = (-5061861506989809446335169315821 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.hi) - (1 : Rat))) = N3.frac (-5061861506989809446335169315821) (7337498886942552856733941760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (680605039807 : Int) * (1157949043095621622703325184 : Int) = (852482376829805390472890625 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.hi) = N3.frac (852482376829805390472890625) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7337498886942552856733941760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5061861506989809446335169315821 : Int) * 1157949043095621622703325184 + (852482376829805390472890625 : Int) * 7337498886942552856733941760000) * (741087387581197838530128117760000 : Int) = (34340708965104695822797899102079 : Int) * 7337498886942552856733941760000 * 1157949043095621622703325184 := rfl
  have hBridge77 : ((q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.hi)) = N3.frac (34340708965104695822797899102079) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92635923447649729816266014720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (50949468906 : Int) * 92635923447649729816266014720000 ≤ (4292588620320453388075701232979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26649507416302080984212207304704 rfl
  have hInt80 : (4292588620320453388075701232979 : Int) * 1099511627776 < ((50949468906 : Int)+1) * 92635923447649729816266014720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65986416031347648832053807415295 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.lo))) = N3.frac (50949468906) 1099511627776 := root129_rdn_cert (50949468906 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (741087387581197838530128117760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((50949468911 : Int)-1) * 741087387581197838530128117760000 < (34340708965104695822797899102079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42781111635903058269951234146303 rfl
  have hInt84 : (34340708965104695822797899102079 : Int) * 1099511627776 ≤ (50949468911 : Int) * 741087387581197838530128117760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698306275945294780260176883613696 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.hi))) = N3.frac (50949468911) 1099511627776 := root129_rup_cert (50949468911 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P02.g.lo = N3.frac (25474734453) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (50949468906 : Int) * 549755813888 = (25474734453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.lo))) = q11EdgeS004G004082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P02.g.hi = N3.frac (50949468911) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (50949468911 : Int) * 1099511627776 = (50949468911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P02AtanValue.hi))) = q11EdgeS004G004082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P02.l.lo = N3.frac (164660029215) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (164660029215 : Int) * 274877906944 = (164660029215 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.lo) = q11EdgeS004G004082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P02.l.hi = N3.frac (1317280233723) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1317280233723 : Int) * 2199023255552 = (1317280233723 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P02LogValue.hi) = q11EdgeS004G004082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P02.a.lo = N3.frac (340302519903) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (340302519903 : Int) * 274877906944 = (340302519903 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G004082P02AtanValue.lo = q11EdgeS004G004082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P02.a.hi = N3.frac (680605039807) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (680605039807 : Int) * 549755813888 = (680605039807 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G004082P02AtanValue.hi = q11EdgeS004G004082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P02_exact : edge (q11EdgeS004G004082X - pinnedEdge 2) q11EdgeS004G004082Y = q11EdgeS004G004082P02 := by
  rw [q11EdgeS004G004082P02U_exact]
  exact q11EdgeS004G004082P02AtU_exact

end Li2Lean.P0.Q11Data
end
