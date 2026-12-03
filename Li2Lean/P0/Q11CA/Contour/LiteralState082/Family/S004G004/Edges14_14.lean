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
def q11EdgeS004G004082E0U : Rat := ((748318969553056415249 : Rat) / 337007526277920005000)
def q11EdgeS004G004082E0LogArgument : Rat := ((600143754741085767415712765010074319732001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082E0AtanArgument : Rat := ((748318969553056415249 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082E0U_exact : q11EdgeS004G004082X = q11EdgeS004G004082E0U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082E0U = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748318969553056415249 : Int) * 337007526277920005000 = (748318969553056415249 : Int) * 337007526277920005000 := rfl
  have hBridge6 : q11EdgeS004G004082X = q11EdgeS004G004082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G004082E0LogArgument_exact : q11EdgeS004G004082E0U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082E0LogArgument := by
  have hBridge1 : q11EdgeS004G004082E0U = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748318969553056415249 : Int) * (748318969553056415249 : Int) * (113574072767962942699154789179200025000000 : Int) = (559981280192948174221806515010074319732001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082E0U * q11EdgeS004G004082E0U) = N3.frac (559981280192948174221806515010074319732001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0U ^ 2) = (q11EdgeS004G004082E0U * q11EdgeS004G004082E0U) := pow_two q11EdgeS004G004082E0U
  have hBridge8 : (q11EdgeS004G004082E0U ^ 2) = N3.frac (559981280192948174221806515010074319732001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((559981280192948174221806515010074319732001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (600143754741085767415712765010074319732001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082E0U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (600143754741085767415712765010074319732001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082E0LogArgument = N3.frac (600143754741085767415712765010074319732001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (600143754741085767415712765010074319732001 : Int) * 113574072767962942699154789179200025000000 = (600143754741085767415712765010074319732001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082E0U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082E0AtanArgument_exact : q11EdgeS004G004082E0U / q11EdgeS004G004082Y = q11EdgeS004G004082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G004082E0U = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (748318969553056415249 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (748318969553056415249 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082E0U / q11EdgeS004G004082Y) = N3.frac (748318969553056415249) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082E0AtanArgument = N3.frac (748318969553056415249) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (748318969553056415249 : Int) * 200405774737500000000 = (748318969553056415249 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082E0U / q11EdgeS004G004082Y) = q11EdgeS004G004082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082E0LogK : Int := 2
def q11EdgeS004G004082E0LogDown : Rat := ((1452499282171 : Rat) / 1099511627776)
def q11EdgeS004G004082E0LogUp : Rat := ((363124820543 : Rat) / 274877906944)
def q11EdgeS004G004082E0LogY : Rat := ((352987654395 : Rat) / 2552010909947)
theorem q11EdgeS004G004082E0LogK_exact : logRed q11EdgeS004G004082E0LogArgument = q11EdgeS004G004082E0LogK := by
  have hBridge1 : q11EdgeS004G004082E0LogArgument = N3.frac (600143754741085767415712765010074319732001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-32074432142774817905876381281944695731999 : Int) * 600143754741085767415712765010074319732001 + (169486482858461834756935931860028055602168 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082E0LogArgument.num = (600143754741085767415712765010074319732001 : Int) ∧ q11EdgeS004G004082E0LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (-32074432142774817905876381281944695731999) (169486482858461834756935931860028055602168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 600143754741085767415712765010074319732001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (600143754741085767415712765010074319732001 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 600143754741085767415712765010074319732001 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (600143754741085767415712765010074319732001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (600143754741085767415712765010074319732001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082E0LogArgument / pow2z (2 : Int)) = N3.frac (600143754741085767415712765010074319732001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (600143754741085767415712765010074319732001 : Int) * 3 ≤ (4 : Int) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16753900064149780939338331836977440803997 rfl
  have hBridge42 : (q11EdgeS004G004082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (454296291071851770796619156716800100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454296291071851770796619156716800099999999 rfl
  have hInt45 : (2 : Int) * 454296291071851770796619156716800100000000 ≤ (600143754741085767415712765010074319732001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891838682079553760653899981596622759196003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G004082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 600143754741085767415712765010074319732001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G004082E0LogDown_exact : rdn (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK) = q11EdgeS004G004082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G004082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogArgument = N3.frac (600143754741085767415712765010074319732001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (454296291071851770796619156716800100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (600143754741085767415712765010074319732001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (600143754741085767415712765010074319732001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK) = N3.frac (600143754741085767415712765010074319732001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (454296291071851770796619156716800100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1452499282171 : Int) * 454296291071851770796619156716800100000000 ≤ (600143754741085767415712765010074319732001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159356291071937170669093941167278487659776 rfl
  have hInt18 : (600143754741085767415712765010074319732001 : Int) * 1099511627776 < ((1452499282171 : Int)+1) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294939999999914600127525215549521612340223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK)) = N3.frac (1452499282171) 1099511627776 := root129_rdn_cert (1452499282171 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082E0LogDown = N3.frac (1452499282171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452499282171 : Int) * 1099511627776 = (1452499282171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK)) = q11EdgeS004G004082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082E0LogUp_exact : rup (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK) = q11EdgeS004G004082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G004082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogArgument = N3.frac (600143754741085767415712765010074319732001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (454296291071851770796619156716800100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (600143754741085767415712765010074319732001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (600143754741085767415712765010074319732001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK) = N3.frac (600143754741085767415712765010074319732001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (454296291071851770796619156716800100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1452499282172 : Int)-1) * 454296291071851770796619156716800100000000 < (600143754741085767415712765010074319732001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159356291071937170669093941167278487659775 rfl
  have hInt18 : (600143754741085767415712765010074319732001 : Int) * 1099511627776 ≤ (1452499282172 : Int) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294939999999914600127525215549521612340224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK)) = N3.frac (1452499282172) 1099511627776 := root129_rup_cert (1452499282172 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082E0LogUp = N3.frac (363124820543) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452499282172 : Int) * 274877906944 = (363124820543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082E0LogArgument / pow2z q11EdgeS004G004082E0LogK)) = q11EdgeS004G004082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082E0LogY_exact : logCoordinate q11EdgeS004G004082E0LogDown = q11EdgeS004G004082E0LogY := by
  have hBridge1 : q11EdgeS004G004082E0LogDown = N3.frac (1452499282171) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1452499282171 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (352987654395 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082E0LogDown - (1 : Rat)) = N3.frac (352987654395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1452499282171 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552010909947 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082E0LogDown + (1 : Rat)) = N3.frac (2552010909947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352987654395 : Int) * 1099511627776 * (2552010909947 : Int) = (352987654395 : Int) * 1099511627776 * (2552010909947 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082E0LogDown - (1 : Rat)) / (q11EdgeS004G004082E0LogDown + (1 : Rat))) = N3.frac (352987654395) (2552010909947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082E0LogDown = ((q11EdgeS004G004082E0LogDown - (1 : Rat)) / (q11EdgeS004G004082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082E0LogDown = N3.frac (352987654395) (2552010909947) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt23 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352987654395 : Int) * 2552010909947 = (352987654395 : Int) * 2552010909947 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082E0LogDown = q11EdgeS004G004082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082E0LogH0 : Rat := ((908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748 : Rat) / 902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773)
def q11EdgeS004G004082E0LogH1 : Rat := ((140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717 : Rat) / 415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391)
def q11EdgeS004G004082E0LogH2 : Rat := ((21565971781865033900501345758786203466638392113540491609194105202971835475808 : Rat) / 106354504745915788742799624373102231699119342983004425545077818765216643734665)
def q11EdgeS004G004082E0LogH3 : Rat := ((473627864787438354827492069774152735853231322763591 : Rat) / 3266034980508218435048295765285079631580700002007037)
def q11EdgeS004G004082E0LogH4 : Rat := ((72761759086771220044315124 : Rat) / 644763208764362979410738091)
def q11EdgeS004G004082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082E0LogP1 : Rat := ((124600284155283962816025 : Rat) / 6512759684488514943542809)
def q11EdgeS004G004082E0LogP2 : Rat := ((15525230811577507759157418610048634847996800625 : Rat) / 42416038707898940714912932016689345864684415610481)
def q11EdgeS004G004082E0LogP3 : Rat := ((1934448170698927318858425307464186668500015742119525716210665480015625 : Rat) / 276245466872508542189089933436629173244465825929881624792409918870692581129)
def q11EdgeS004G004082E0LogP4 : Rat := ((241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625 : Rat) / 1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361)
def q11EdgeS004G004082E0LogP5 : Rat := ((30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625 : Rat) / 11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049)
def q11EdgeS004G004082E0LogP6 : Rat := ((3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625 : Rat) / 76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641)
theorem q11EdgeS004G004082E0LogH6_exact : hsum (q11EdgeS004G004082E0LogY ^ 2) 6 0 = q11EdgeS004G004082E0LogH6 := by
  have hBridge1 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt2 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge6 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge8 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082E0LogH5_exact : hsum (q11EdgeS004G004082E0LogY ^ 2) 5 1 = q11EdgeS004G004082E0LogH5 := by
  have hBridge1 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt2 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge6 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge8 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124600284155283962816025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6512759684488514943542809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH6)) = q11EdgeS004G004082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 5 0 q11EdgeS004G004082E0LogH6 q11EdgeS004G004082E0LogH5 q11EdgeS004G004082E0LogH6_exact hBridge32
theorem q11EdgeS004G004082E0LogH4_exact : hsum (q11EdgeS004G004082E0LogY ^ 2) 4 2 = q11EdgeS004G004082E0LogH4 := by
  have hBridge1 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt2 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge6 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge8 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogH4 = N3.frac (72761759086771220044315124) (644763208764362979410738091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71640356529373664378970899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124600284155283962816025 : Int) * (1 : Int) * (71640356529373664378970899 : Int) = (124600284155283962816025 : Int) * 6512759684488514943542809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH5) = N3.frac (124600284155283962816025) (71640356529373664378970899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71640356529373664378970899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644763208764362979410738091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71640356529373664378970899 + (124600284155283962816025 : Int) * 9) * (644763208764362979410738091 : Int) = (72761759086771220044315124 : Int) * 9 * 71640356529373664378970899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH5)) = N3.frac (72761759086771220044315124) (644763208764362979410738091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644763208764362979410738091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644763208764362979410738091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72761759086771220044315124 : Int) * 644763208764362979410738091 = (72761759086771220044315124 : Int) * 644763208764362979410738091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH5)) = q11EdgeS004G004082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 4 1 q11EdgeS004G004082E0LogH5 q11EdgeS004G004082E0LogH4 q11EdgeS004G004082E0LogH5_exact hBridge32
theorem q11EdgeS004G004082E0LogH3_exact : hsum (q11EdgeS004G004082E0LogY ^ 2) 3 3 = q11EdgeS004G004082E0LogH3 := by
  have hBridge1 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt2 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge6 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge8 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogH3 = N3.frac (473627864787438354827492069774152735853231322763591) (3266034980508218435048295765285079631580700002007037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E0LogH4 = N3.frac (72761759086771220044315124) (644763208764362979410738091) := rfl
  have hInt19 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644763208764362979410738091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (466576425786888347864042252183582804511528571715291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124600284155283962816025 : Int) * (72761759086771220044315124 : Int) * (466576425786888347864042252183582804511528571715291 : Int) = (1007348428650000994778545370081418763100393006900 : Int) * 6512759684488514943542809 * 644763208764362979410738091 := rfl
  have hBridge23 : ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH4) = N3.frac (1007348428650000994778545370081418763100393006900) (466576425786888347864042252183582804511528571715291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466576425786888347864042252183582804511528571715291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3266034980508218435048295765285079631580700002007037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 466576425786888347864042252183582804511528571715291 + (1007348428650000994778545370081418763100393006900 : Int) * 7) * (3266034980508218435048295765285079631580700002007037 : Int) = (473627864787438354827492069774152735853231322763591 : Int) * 7 * 466576425786888347864042252183582804511528571715291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH4)) = N3.frac (473627864787438354827492069774152735853231322763591) (3266034980508218435048295765285079631580700002007037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3266034980508218435048295765285079631580700002007037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3266034980508218435048295765285079631580700002007037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (473627864787438354827492069774152735853231322763591 : Int) * 3266034980508218435048295765285079631580700002007037 = (473627864787438354827492069774152735853231322763591 : Int) * 3266034980508218435048295765285079631580700002007037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH4)) = q11EdgeS004G004082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 3 2 q11EdgeS004G004082E0LogH4 q11EdgeS004G004082E0LogH3 q11EdgeS004G004082E0LogH4_exact hBridge32
theorem q11EdgeS004G004082E0LogH2_exact : hsum (q11EdgeS004G004082E0LogY ^ 2) 2 4 = q11EdgeS004G004082E0LogH2 := by
  have hBridge1 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt2 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge6 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge8 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogH2 = N3.frac (21565971781865033900501345758786203466638392113540491609194105202971835475808) (106354504745915788742799624373102231699119342983004425545077818765216643734665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E0LogH3 = N3.frac (473627864787438354827492069774152735853231322763591) (3266034980508218435048295765285079631580700002007037) := rfl
  have hInt19 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3266034980508218435048295765285079631580700002007037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21270900949183157748559924874620446339823868596600885109015563753043328746933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124600284155283962816025 : Int) * (473627864787438354827492069774152735853231322763591 : Int) * (21270900949183157748559924874620446339823868596600885109015563753043328746933 : Int) = (59014166536375230388284176833151425362904703387921300035708289985701345775 : Int) * 6512759684488514943542809 * 3266034980508218435048295765285079631580700002007037 := rfl
  have hBridge23 : ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH3) = N3.frac (59014166536375230388284176833151425362904703387921300035708289985701345775) (21270900949183157748559924874620446339823868596600885109015563753043328746933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21270900949183157748559924874620446339823868596600885109015563753043328746933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106354504745915788742799624373102231699119342983004425545077818765216643734665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21270900949183157748559924874620446339823868596600885109015563753043328746933 + (59014166536375230388284176833151425362904703387921300035708289985701345775 : Int) * 5) * (106354504745915788742799624373102231699119342983004425545077818765216643734665 : Int) = (21565971781865033900501345758786203466638392113540491609194105202971835475808 : Int) * 5 * 21270900949183157748559924874620446339823868596600885109015563753043328746933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH3)) = N3.frac (21565971781865033900501345758786203466638392113540491609194105202971835475808) (106354504745915788742799624373102231699119342983004425545077818765216643734665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106354504745915788742799624373102231699119342983004425545077818765216643734665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106354504745915788742799624373102231699119342983004425545077818765216643734665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21565971781865033900501345758786203466638392113540491609194105202971835475808 : Int) * 106354504745915788742799624373102231699119342983004425545077818765216643734665 = (21565971781865033900501345758786203466638392113540491609194105202971835475808 : Int) * 106354504745915788742799624373102231699119342983004425545077818765216643734665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH3)) = q11EdgeS004G004082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 2 3 q11EdgeS004G004082E0LogH3 q11EdgeS004G004082E0LogH2 q11EdgeS004G004082E0LogH3_exact hBridge32
theorem q11EdgeS004G004082E0LogH1_exact : hsum (q11EdgeS004G004082E0LogY ^ 2) 1 5 = q11EdgeS004G004082E0LogH1 := by
  have hBridge1 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt2 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge6 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge8 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogH1 = N3.frac (140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717) (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E0LogH2 = N3.frac (21565971781865033900501345758786203466638392113540491609194105202971835475808) (106354504745915788742799624373102231699119342983004425545077818765216643734665) := rfl
  have hInt19 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106354504745915788742799624373102231699119342983004425545077818765216643734665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138532266154588555492928180458919718430637808808457369631493934211184940526253938013735932153612954797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124600284155283962816025 : Int) * (21565971781865033900501345758786203466638392113540491609194105202971835475808 : Int) * (138532266154588555492928180458919718430637808808457369631493934211184940526253938013735932153612954797 : Int) = (537425242421043766787733952111506698327551368140352306513783565674292858528370482964542687088444640 : Int) * 6512759684488514943542809 * 106354504745915788742799624373102231699119342983004425545077818765216643734665 := rfl
  have hBridge23 : ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH2) = N3.frac (537425242421043766787733952111506698327551368140352306513783565674292858528370482964542687088444640) (138532266154588555492928180458919718430637808808457369631493934211184940526253938013735932153612954797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138532266154588555492928180458919718430637808808457369631493934211184940526253938013735932153612954797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138532266154588555492928180458919718430637808808457369631493934211184940526253938013735932153612954797 + (537425242421043766787733952111506698327551368140352306513783565674292858528370482964542687088444640 : Int) * 3) * (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 : Int) = (140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717 : Int) * 3 * 138532266154588555492928180458919718430637808808457369631493934211184940526253938013735932153612954797 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH2)) = N3.frac (140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717) (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717 : Int) * 415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 = (140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717 : Int) * 415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH2)) = q11EdgeS004G004082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 1 4 q11EdgeS004G004082E0LogH2 q11EdgeS004G004082E0LogH1 q11EdgeS004G004082E0LogH2_exact hBridge32
theorem q11EdgeS004G004082E0LogH0_exact : hsum (q11EdgeS004G004082E0LogY ^ 2) 0 6 = q11EdgeS004G004082E0LogH0 := by
  have hBridge1 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt2 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge6 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge8 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082E0LogH0 = N3.frac (908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748) (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082E0LogH1 = N3.frac (140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717) (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391) := rfl
  have hInt19 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124600284155283962816025 : Int) * (140144541881851686793291382315254238525620462912878426551035284908207819101839049462629560214878288717 : Int) * (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) = (5820683247096938150257823714005546411453687468170947729329132713745326819921218440688941753006078395266118174033904101429975 : Int) * 6512759684488514943542809 * 415596798463765666478784541376759155291913426425372108894481802633554821578761814041207796460838864391 := rfl
  have hBridge23 : ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH1) = N3.frac (5820683247096938150257823714005546411453687468170947729329132713745326819921218440688941753006078395266118174033904101429975) (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 + (5820683247096938150257823714005546411453687468170947729329132713745326819921218440688941753006078395266118174033904101429975 : Int) * 1) * (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) = (908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748 : Int) * 1 * 902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH1)) = N3.frac (908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748) (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748 : Int) * 902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 = (908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748 : Int) * 902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082E0LogY ^ 2) * q11EdgeS004G004082E0LogH1)) = q11EdgeS004G004082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 0 5 q11EdgeS004G004082E0LogH1 q11EdgeS004G004082E0LogH0 q11EdgeS004G004082E0LogH1_exact hBridge32
theorem q11EdgeS004G004082E0LogP0_exact : (q11EdgeS004G004082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082E0LogP0 := by
  have hBridge1 : q11EdgeS004G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082E0LogP1_exact : (q11EdgeS004G004082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082E0LogP1 := by
  have hBridge1 : q11EdgeS004G004082E0LogP1 = N3.frac (124600284155283962816025) (6512759684488514943542809) := rfl
  have hBridge2 : q11EdgeS004G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt4 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge8 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge10 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124600284155283962816025 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 1 * 6512759684488514943542809 := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogP0 * (q11EdgeS004G004082E0LogY ^ 2)) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124600284155283962816025 : Int) * 6512759684488514943542809 = (124600284155283962816025 : Int) * 6512759684488514943542809 := rfl
  have hBridge19 : (q11EdgeS004G004082E0LogP0 * (q11EdgeS004G004082E0LogY ^ 2)) = q11EdgeS004G004082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 0 q11EdgeS004G004082E0LogP0 q11EdgeS004G004082E0LogP1 q11EdgeS004G004082E0LogP0_exact hBridge19
theorem q11EdgeS004G004082E0LogP2_exact : (q11EdgeS004G004082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082E0LogP2 := by
  have hBridge1 : q11EdgeS004G004082E0LogP2 = N3.frac (15525230811577507759157418610048634847996800625) (42416038707898940714912932016689345864684415610481) := rfl
  have hBridge2 : q11EdgeS004G004082E0LogP1 = N3.frac (124600284155283962816025) (6512759684488514943542809) := rfl
  have hBridge3 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt4 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge8 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge10 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge9.trans hBridge8
  have hInt11 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42416038707898940714912932016689345864684415610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124600284155283962816025 : Int) * (124600284155283962816025 : Int) * (42416038707898940714912932016689345864684415610481 : Int) = (15525230811577507759157418610048634847996800625 : Int) * 6512759684488514943542809 * 6512759684488514943542809 := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogP1 * (q11EdgeS004G004082E0LogY ^ 2)) = N3.frac (15525230811577507759157418610048634847996800625) (42416038707898940714912932016689345864684415610481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42416038707898940714912932016689345864684415610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42416038707898940714912932016689345864684415610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15525230811577507759157418610048634847996800625 : Int) * 42416038707898940714912932016689345864684415610481 = (15525230811577507759157418610048634847996800625 : Int) * 42416038707898940714912932016689345864684415610481 := rfl
  have hBridge19 : (q11EdgeS004G004082E0LogP1 * (q11EdgeS004G004082E0LogY ^ 2)) = q11EdgeS004G004082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 1 q11EdgeS004G004082E0LogP1 q11EdgeS004G004082E0LogP2 q11EdgeS004G004082E0LogP1_exact hBridge19
theorem q11EdgeS004G004082E0LogP3_exact : (q11EdgeS004G004082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082E0LogP3 := by
  have hBridge1 : q11EdgeS004G004082E0LogP3 = N3.frac (1934448170698927318858425307464186668500015742119525716210665480015625) (276245466872508542189089933436629173244465825929881624792409918870692581129) := rfl
  have hBridge2 : q11EdgeS004G004082E0LogP2 = N3.frac (15525230811577507759157418610048634847996800625) (42416038707898940714912932016689345864684415610481) := rfl
  have hBridge3 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt4 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge8 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge10 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge9.trans hBridge8
  have hInt11 : (42416038707898940714912932016689345864684415610481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (276245466872508542189089933436629173244465825929881624792409918870692581129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15525230811577507759157418610048634847996800625 : Int) * (124600284155283962816025 : Int) * (276245466872508542189089933436629173244465825929881624792409918870692581129 : Int) = (1934448170698927318858425307464186668500015742119525716210665480015625 : Int) * 42416038707898940714912932016689345864684415610481 * 6512759684488514943542809 := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogP2 * (q11EdgeS004G004082E0LogY ^ 2)) = N3.frac (1934448170698927318858425307464186668500015742119525716210665480015625) (276245466872508542189089933436629173244465825929881624792409918870692581129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276245466872508542189089933436629173244465825929881624792409918870692581129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (276245466872508542189089933436629173244465825929881624792409918870692581129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1934448170698927318858425307464186668500015742119525716210665480015625 : Int) * 276245466872508542189089933436629173244465825929881624792409918870692581129 = (1934448170698927318858425307464186668500015742119525716210665480015625 : Int) * 276245466872508542189089933436629173244465825929881624792409918870692581129 := rfl
  have hBridge19 : (q11EdgeS004G004082E0LogP2 * (q11EdgeS004G004082E0LogY ^ 2)) = q11EdgeS004G004082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 2 q11EdgeS004G004082E0LogP2 q11EdgeS004G004082E0LogP3 q11EdgeS004G004082E0LogP2_exact hBridge19
theorem q11EdgeS004G004082E0LogP4_exact : (q11EdgeS004G004082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082E0LogP4 := by
  have hBridge1 : q11EdgeS004G004082E0LogP4 = N3.frac (241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625) (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361) := rfl
  have hBridge2 : q11EdgeS004G004082E0LogP3 = N3.frac (1934448170698927318858425307464186668500015742119525716210665480015625) (276245466872508542189089933436629173244465825929881624792409918870692581129) := rfl
  have hBridge3 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt4 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge8 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge10 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge9.trans hBridge8
  have hInt11 : (276245466872508542189089933436629173244465825929881624792409918870692581129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1934448170698927318858425307464186668500015742119525716210665480015625 : Int) * (124600284155283962816025 : Int) * (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 : Int) = (241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625 : Int) * 276245466872508542189089933436629173244465825929881624792409918870692581129 * 6512759684488514943542809 := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogP3 * (q11EdgeS004G004082E0LogY ^ 2)) = N3.frac (241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625) (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625 : Int) * 1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 = (241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625 : Int) * 1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 := rfl
  have hBridge19 : (q11EdgeS004G004082E0LogP3 * (q11EdgeS004G004082E0LogY ^ 2)) = q11EdgeS004G004082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 3 q11EdgeS004G004082E0LogP3 q11EdgeS004G004082E0LogP4 q11EdgeS004G004082E0LogP3_exact hBridge19
theorem q11EdgeS004G004082E0LogP5_exact : (q11EdgeS004G004082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082E0LogP5 := by
  have hBridge1 : q11EdgeS004G004082E0LogP5 = N3.frac (30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625) (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049) := rfl
  have hBridge2 : q11EdgeS004G004082E0LogP4 = N3.frac (241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625) (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361) := rfl
  have hBridge3 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt4 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge8 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge10 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge9.trans hBridge8
  have hInt11 : (1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241032791752755600233458160819790742919669405988289633846567899376108934401766370236000390625 : Int) * (124600284155283962816025 : Int) * (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 : Int) = (30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625 : Int) * 1799120339669981240167898447518437901696594919590355449759661483262142084756544649529038079917051361 * 6512759684488514943542809 := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogP4 * (q11EdgeS004G004082E0LogY ^ 2)) = N3.frac (30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625) (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625 : Int) * 11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 = (30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625 : Int) * 11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 := rfl
  have hBridge19 : (q11EdgeS004G004082E0LogP4 * (q11EdgeS004G004082E0LogY ^ 2)) = q11EdgeS004G004082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 4 q11EdgeS004G004082E0LogP4 q11EdgeS004G004082E0LogP5 q11EdgeS004G004082E0LogP4_exact hBridge19
theorem q11EdgeS004G004082E0LogP6_exact : (q11EdgeS004G004082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082E0LogP6 := by
  have hBridge1 : q11EdgeS004G004082E0LogP6 = N3.frac (3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625) (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641) := rfl
  have hBridge2 : q11EdgeS004G004082E0LogP5 = N3.frac (30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625) (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049) := rfl
  have hBridge3 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hInt4 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge8 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge10 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge9.trans hBridge8
  have hInt11 : (11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30032754343134732643656951052245496242199767426711643134609739656365008018182553398948470659792355461629875009765625 : Int) * (124600284155283962816025 : Int) * (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 : Int) = (3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625 : Int) * 11717238415745936857162410636811885280340693563782676197844209865274321417605827833259413455410790427199845345468682155213049 * 6512759684488514943542809 := rfl
  have hBridge15 : (q11EdgeS004G004082E0LogP5 * (q11EdgeS004G004082E0LogY ^ 2)) = N3.frac (3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625) (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625 : Int) * 76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 = (3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625 : Int) * 76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 := rfl
  have hBridge19 : (q11EdgeS004G004082E0LogP5 * (q11EdgeS004G004082E0LogY ^ 2)) = q11EdgeS004G004082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0LogY ^ 2) 5 q11EdgeS004G004082E0LogP5 q11EdgeS004G004082E0LogP6 q11EdgeS004G004082E0LogP5_exact hBridge19
def q11EdgeS004G004082E0LogPositive : QI := ⟨((915186183565 : Rat) / 549755813888), ((1830372367163 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082E0LogPositive_exact : logPos q11EdgeS004G004082E0LogArgument q11EdgeS004G004082E0LogK = q11EdgeS004G004082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082E0LogArgument q11EdgeS004G004082E0LogK q11EdgeS004G004082E0LogDown q11EdgeS004G004082E0LogUp q11EdgeS004G004082E0LogY q11EdgeS004G004082E0LogH0 q11EdgeS004G004082E0LogP6 q11EdgeS004G004082E0LogPositive
    q11EdgeS004G004082E0LogDown_exact q11EdgeS004G004082E0LogUp_exact q11EdgeS004G004082E0LogY_exact q11EdgeS004G004082E0LogH0_exact q11EdgeS004G004082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E0LogDown = N3.frac (1452499282171) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082E0LogUp = N3.frac (363124820543) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082E0LogY = N3.frac (352987654395) (2552010909947) := rfl
  have hBridge7 : q11EdgeS004G004082E0LogH0 = N3.frac (908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748) (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773) := rfl
  have hBridge8 : q11EdgeS004G004082E0LogP6 = N3.frac (3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625) (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1452499282171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452499282170 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2552010909947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552010909946 rfl
  have hInt15 : (0 : Int) * 2552010909947 ≤ (352987654395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352987654395 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G004082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352987654395 : Int) * (908048041259534076151763442748520712997687091879437014963333292339868075975569961601663777819636941289654209775122430052834748 : Int) * (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 : Int) = (320529748162177114971384285698710198337126555622691324045047535793662853282358092068991514261988071276327365789157747008302593617070917460 : Int) * 2552010909947 * 902227358012437138001505619034515166586233404411266067234004159626122749155648743160974836066630862894388091601088525951404773 := rfl
  have hBridge21 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0) = N3.frac (320529748162177114971384285698710198337126555622691324045047535793662853282358092068991514261988071276327365789157747008302593617070917460) (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (320529748162177114971384285698710198337126555622691324045047535793662853282358092068991514261988071276327365789157747008302593617070917460 : Int) * (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 : Int) = (641059496324354229942768571397420396674253111245382648090095071587325706564716184137983028523976142552654731578315494016605187234141834920 : Int) * 1 * 2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) = N3.frac (641059496324354229942768571397420396674253111245382648090095071587325706564716184137983028523976142552654731578315494016605187234141834920) (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (194747928488394181237853546158993885583761775389512523566179380640603199496233528065053636232535168890637180971335047017552474057752797762633772650772417646834027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352987654395 : Int) * (3742089725120426246345874047258193403271936941655742473218417582203810693276613083664555344678498166818270352652582483095213696250244140625 : Int) * (194747928488394181237853546158993885583761775389512523566179380640603199496233528065053636232535168890637180971335047017552474057752797762633772650772417646834027 : Int) = (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875 : Int) * 2552010909947 * 76311557967610214413282773749152143159320129621607491652974390183234303718531103835342061580688265221567434062450039064630145381384045677080246914641 := rfl
  have hBridge31 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) = N3.frac (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875) (194747928488394181237853546158993885583761775389512523566179380640603199496233528065053636232535168890637180971335047017552474057752797762633772650772417646834027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2552010909947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (352987654395 : Int) * (352987654395 : Int) * (6512759684488514943542809 : Int) = (124600284155283962816025 : Int) * 2552010909947 * 2552010909947 := rfl
  have hBridge36 : (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) = N3.frac (124600284155283962816025) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G004082E0LogY ^ 2) = (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogY) := pow_two q11EdgeS004G004082E0LogY
  have hBridge38 : (q11EdgeS004G004082E0LogY ^ 2) = N3.frac (124600284155283962816025) (6512759684488514943542809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6512759684488514943542809 - (124600284155283962816025 : Int) * 1) * (6512759684488514943542809 : Int) = (6388159400333230980726784 : Int) * 1 * 6512759684488514943542809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2)) = N3.frac (6388159400333230980726784) (6512759684488514943542809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (194747928488394181237853546158993885583761775389512523566179380640603199496233528065053636232535168890637180971335047017552474057752797762633772650772417646834027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6512759684488514943542809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191022065965614399171491386176201149001509086346011999075328067177056536341982294808025342106464445585818458289471245132699499489865748947586459751658750006525952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6388159400333230980726784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875 : Int) * 6512759684488514943542809 * (191022065965614399171491386176201149001509086346011999075328067177056536341982294808025342106464445585818458289471245132699499489865748947586459751658750006525952 : Int) = (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875 : Int) * 194747928488394181237853546158993885583761775389512523566179380640603199496233528065053636232535168890637180971335047017552474057752797762633772650772417646834027 * (6388159400333230980726784 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))) = N3.frac (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875) (191022065965614399171491386176201149001509086346011999075328067177056536341982294808025342106464445585818458289471245132699499489865748947586459751658750006525952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191022065965614399171491386176201149001509086346011999075328067177056536341982294808025342106464445585818458289471245132699499489865748947586459751658750006525952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875 : Int) * (95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 : Int) = (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875 : Int) * 1 * 191022065965614399171491386176201149001509086346011999075328067177056536341982294808025342106464445585818458289471245132699499489865748947586459751658750006525952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2)))) = N3.frac (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875) (95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G004082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G004082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G004082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((363124820543 : Int) * 1099511627776 - (1452499282171 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G004082E0LogUp - q11EdgeS004G004082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1452499282171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1452499282171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1452499282171 : Int) = (1 : Int) * 1099511627776 * (1452499282171 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G004082E0LogUp - q11EdgeS004G004082E0LogDown) / q11EdgeS004G004082E0LogDown) = N3.frac (1) (1452499282171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((641059496324354229942768571397420396674253111245382648090095071587325706564716184137983028523976142552654731578315494016605187234141834920 : Int) * 95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 - (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875 : Int) * 2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031) * (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) = (292513589100992102893838161469010089023397776528235097595465422461594524579783872976865144663845626997725016580074572740868708313503591735283346131556458852769895 : Int) * 2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 * 95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) = N3.frac (292513589100992102893838161469010089023397776528235097595465422461594524579783872976865144663845626997725016580074572740868708313503591735283346131556458852769895) (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G004082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((292513589100992102893838161469010089023397776528235097595465422461594524579783872976865144663845626997725016580074572740868708313503591735283346131556458852769895 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736) * (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 : Int) = (833980588930992453735629842427772146918166676700872048638561010072239412896432005125303277844122748524155755244436551827835399990618104907340577744376190265000689385969559946387 : Int) * 1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) + ((q11EdgeS004G004082E0LogK : Rat) * L2.lo)) = N3.frac (833980588930992453735629842427772146918166676700872048638561010072239412896432005125303277844122748524155755244436551827835399990618104907340577744376190265000689385969559946387) (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((641059496324354229942768571397420396674253111245382648090095071587325706564716184137983028523976142552654731578315494016605187234141834920 : Int) * 95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 + (1320911474605889569600224519827775070366223339363410503203545328855750231450330449312719282118723813296488672013804557047044222090651686145311279296875 : Int) * 2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031) * (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) = (292513589130052155335167732000215028459608828076292011061460453532072521814610378068772414548725451204336940472597323525172408568538564621277683226753306997301145 : Int) * 2302494060900397441894358767888306573879705800034922760060175036787844556384224374969346284489971782737661151806654717248945418646648977031 * 95511032982807199585745693088100574500754543173005999537664033588528268170991147404012671053232222792909229144735622566349749744932874473793229875829375003262976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) = N3.frac (292513589130052155335167732000215028459608828076292011061460453532072521814610378068772414548725451204336940472597323525172408568538564621277683226753306997301145) (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1452499282171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((292513589130052155335167732000215028459608828076292011061460453532072521814610378068772414548725451204336940472597323525172408568538564621277683226753306997301145 : Int) * 1452499282171 + (1 : Int) * 1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736) * (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) = (292513589130775475047409208705227203541298145138921324469405706755375434310156116254646837164556811811011850888821950505344423988936158050384984598097032724619161 : Int) * 1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 * 1452499282171 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) + ((q11EdgeS004G004082E0LogUp - q11EdgeS004G004082E0LogDown) / q11EdgeS004G004082E0LogDown)) = N3.frac (292513589130775475047409208705227203541298145138921324469405706755375434310156116254646837164556811811011850888821950505344423988936158050384984598097032724619161) (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G004082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((292513589130775475047409208705227203541298145138921324469405706755375434310156116254646837164556811811011850888821950505344423988936158050384984598097032724619161 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736) * (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 : Int) = (833980588945194272276046698221648257428414276235204533605295364207555804707898628439554850644030904945900632617139382460006896723623986222362728242255741728257867243019619384173 : Int) * 1050621362810879195443202623969106319508299974903065994914304369473810949880902621444139381585554450722001520592091848229847247194261619211725528634123125035892736 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) + ((q11EdgeS004G004082E0LogUp - q11EdgeS004G004082E0LogDown) / q11EdgeS004G004082E0LogDown)) + ((q11EdgeS004G004082E0LogK : Rat) * L2.hi)) = N3.frac (833980588945194272276046698221648257428414276235204533605295364207555804707898628439554850644030904945900632617139382460006896723623986222362728242255741728257867243019619384173) (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1830372367130 : Int) * 500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 ≤ (833980588930992453735629842427772146918166676700872048638561010072239412896432005125303277844122748524155755244436551827835399990618104907340577744376190265000689385969559946387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454348248560210605732672989203600145574644989846092493000362473168040704869916514282088986309712002335321700652406348778487257882628076744312855217331632689556792638381660045312 rfl
  have hInt114 : (833980588930992453735629842427772146918166676700872048638561010072239412896432005125303277844122748524155755244436551827835399990618104907340577744376190265000689385969559946387 : Int) * 1099511627776 < ((1830372367130 : Int)+1) * 500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46627056430023385624750137002371724613257448748280253903202156135801338949941379396642637142262127685774300301311764276669090915294829755418937534993008078443207361618339954687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) + ((q11EdgeS004G004082E0LogK : Rat) * L2.lo))) = N3.frac (1830372367130) 1099511627776 := root129_rdn_cert (1830372367130 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1830372367163 : Int)-1) * 500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 < (833980588945194272276046698221648257428414276235204533605295364207555804707898628439554850644030904945900632617139382460006896723623986222362728242255741728257867243019619384173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38203109625836441807711950214500392352257098195303518388057264845759604781442704957860046418477523910249207235144217511046726410563204172489952893605408634611082596017921589247 rfl
  have hInt118 : (833980588945194272276046698221648257428414276235204533605295364207555804707898628439554850644030904945900632617139382460006896723623986222362728242255741728257867243019619384173 : Int) * 1099511627776 ≤ (1830372367163 : Int) * 500975304990233991357423126205971870187902438594372746903564629303842043819857893678731623451974130021096000953718113055156348797922906499731792752324640768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462772195364397549549711175991471477835645340399069228515507364458082439038415188720871577033496606110846793718573895544109622387359702327241839858719232133388917403982078410752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) + ((q11EdgeS004G004082E0LogUp - q11EdgeS004G004082E0LogDown) / q11EdgeS004G004082E0LogDown)) + ((q11EdgeS004G004082E0LogK : Rat) * L2.hi))) = N3.frac (1830372367163) 1099511627776 := root129_rup_cert (1830372367163 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G004082E0LogPositive.lo = N3.frac (915186183565) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G004082E0LogPositive.hi = N3.frac (1830372367163) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1830372367130 : Int) * 549755813888 = (915186183565 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) + ((q11EdgeS004G004082E0LogK : Rat) * L2.lo))) = q11EdgeS004G004082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1830372367163 : Int) * 1099511627776 = (1830372367163 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082E0LogY * q11EdgeS004G004082E0LogP6) / ((1 : Rat) - (q11EdgeS004G004082E0LogY ^ 2))))) + ((q11EdgeS004G004082E0LogUp - q11EdgeS004G004082E0LogDown) / q11EdgeS004G004082E0LogDown)) + ((q11EdgeS004G004082E0LogK : Rat) * L2.hi))) = q11EdgeS004G004082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G004082E0LogValue : QI := ⟨((915186183565 : Rat) / 549755813888), ((1830372367163 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082E0LogValue_exact : logI q11EdgeS004G004082E0LogArgument = q11EdgeS004G004082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082E0LogArgument q11EdgeS004G004082E0LogK q11EdgeS004G004082E0LogPositive q11EdgeS004G004082E0LogValue q11EdgeS004G004082E0LogK_exact q11EdgeS004G004082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E0LogArgument = N3.frac (600143754741085767415712765010074319732001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (600143754741085767415712765010074319732001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600143754741085767415712765010074319732000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082E0LogPositive.lo = N3.frac (915186183565) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G004082E0LogPositive.hi = N3.frac (1830372367163) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082E0LogValue.lo = N3.frac (915186183565) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G004082E0LogValue.hi = N3.frac (1830372367163) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (915186183565 : Int) * 549755813888 = (915186183565 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G004082E0LogPositive.lo = q11EdgeS004G004082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1830372367163 : Int) * 1099511627776 = (1830372367163 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082E0LogPositive.hi = q11EdgeS004G004082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082E0AtanMagnitude : Rat := ((748318969553056415249 : Rat) / 200405774737500000000)
def q11EdgeS004G004082E0AtanReduced : Rat := ((200405774737500000000 : Rat) / 748318969553056415249)
def q11EdgeS004G004082E0AtanRatio : Rat := ((53304129396943584751 : Rat) / 3193681652949725660996)
def q11EdgeS004G004082E0AtanDown : Rat := ((18351393923 : Rat) / 1099511627776)
def q11EdgeS004G004082E0AtanUp : Rat := ((4587848481 : Rat) / 274877906944)
def q11EdgeS004G004082E0AtanIndex : Nat := 1
theorem q11EdgeS004G004082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082E0AtanArgument = q11EdgeS004G004082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082E0AtanArgument = N3.frac (748318969553056415249) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (748318969553056415249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748318969553056415249 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082E0AtanMagnitude = N3.frac (748318969553056415249) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (748318969553056415249 : Int) * 200405774737500000000 = (748318969553056415249 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082E0AtanArgument = q11EdgeS004G004082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082E0AtanMagnitude = q11EdgeS004G004082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G004082E0AtanMagnitude = N3.frac (748318969553056415249) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (1 : Int) * 200405774737500000000 < (748318969553056415249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547913194815556415248 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200405774737500000000 * (748318969553056415249 : Int) = (200405774737500000000 : Int) * 1 * (748318969553056415249 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082E0AtanMagnitude) = N3.frac (200405774737500000000) (748318969553056415249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082E0AtanReduced = N3.frac (200405774737500000000) (748318969553056415249) := rfl
  have hInt14 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200405774737500000000 : Int) * 748318969553056415249 = (200405774737500000000 : Int) * 748318969553056415249 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082E0AtanMagnitude) = q11EdgeS004G004082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082E0AtanIndex_exact : atIdx q11EdgeS004G004082E0AtanReduced = q11EdgeS004G004082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G004082E0AtanReduced = N3.frac (200405774737500000000) (748318969553056415249) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (748318969553056415249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748318969553056415248 rfl
  have hInt12 : (1 : Int) * 748318969553056415249 ≤ (200405774737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 854927228346943584751 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (748318969553056415249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748318969553056415248 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (200405774737500000000 : Int) * 8 < (3 : Int) * 748318969553056415249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641710710759169245746 rfl
  have hBridge25 : q11EdgeS004G004082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082E0AtanIndex]
theorem q11EdgeS004G004082E0AtanRatio_exact : (q11EdgeS004G004082E0AtanReduced - (q11EdgeS004G004082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082E0AtanReduced * ((q11EdgeS004G004082E0AtanIndex : Rat) / 4)) = q11EdgeS004G004082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G004082E0AtanReduced = N3.frac (200405774737500000000) (748318969553056415249) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2993275878212225660996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200405774737500000000 : Int) * 4 - (1 : Int) * 748318969553056415249) * (2993275878212225660996 : Int) = (53304129396943584751 : Int) * 748318969553056415249 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082E0AtanReduced - ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (53304129396943584751) (2993275878212225660996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200405774737500000000 : Int) * (1 : Int) * (748318969553056415249 : Int) = (50101443684375000000 : Int) * 748318969553056415249 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082E0AtanReduced * ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (50101443684375000000) (748318969553056415249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 748318969553056415249 + (50101443684375000000 : Int) * 1) * (748318969553056415249 : Int) = (798420413237431415249 : Int) * 1 * 748318969553056415249 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082E0AtanReduced * ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (798420413237431415249) (748318969553056415249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2993275878212225660996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (748318969553056415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3193681652949725660996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798420413237431415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53304129396943584751 : Int) * 748318969553056415249 * (3193681652949725660996 : Int) = (53304129396943584751 : Int) * 2993275878212225660996 * (798420413237431415249 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082E0AtanReduced - ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082E0AtanReduced * ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53304129396943584751) (3193681652949725660996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082E0AtanRatio = N3.frac (53304129396943584751) (3193681652949725660996) := rfl
  have hInt35 : (3193681652949725660996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3193681652949725660996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53304129396943584751 : Int) * 3193681652949725660996 = (53304129396943584751 : Int) * 3193681652949725660996 := rfl
  have hBridge38 : ((q11EdgeS004G004082E0AtanReduced - ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082E0AtanReduced * ((q11EdgeS004G004082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082E0AtanDown_exact : rdn q11EdgeS004G004082E0AtanRatio = q11EdgeS004G004082E0AtanDown := by
  have hBridge1 : q11EdgeS004G004082E0AtanRatio = N3.frac (53304129396943584751) (3193681652949725660996) := rfl
  have hInt2 : 0 < (3193681652949725660996 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18351393923 : Int) * 3193681652949725660996 ≤ (53304129396943584751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2477783589093469116468 rfl
  have hInt4 : (53304129396943584751 : Int) * 1099511627776 < ((18351393923 : Int)+1) * 3193681652949725660996 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715898063856256544527 rfl
  have hBridge5 : (rdn q11EdgeS004G004082E0AtanRatio) = N3.frac (18351393923) 1099511627776 := root129_rdn_cert (18351393923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18351393923 : Int) * 1099511627776 = (18351393923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082E0AtanRatio) = q11EdgeS004G004082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082E0AtanUp_exact : rup q11EdgeS004G004082E0AtanRatio = q11EdgeS004G004082E0AtanUp := by
  have hBridge1 : q11EdgeS004G004082E0AtanRatio = N3.frac (53304129396943584751) (3193681652949725660996) := rfl
  have hInt2 : 0 < (3193681652949725660996 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18351393924 : Int)-1) * 3193681652949725660996 < (53304129396943584751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2477783589093469116467 rfl
  have hInt4 : (53304129396943584751 : Int) * 1099511627776 ≤ (18351393924 : Int) * 3193681652949725660996 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 715898063856256544528 rfl
  have hBridge5 : (rup q11EdgeS004G004082E0AtanRatio) = N3.frac (18351393924) 1099511627776 := root129_rup_cert (18351393924 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082E0AtanUp = N3.frac (4587848481) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18351393924 : Int) * 274877906944 = (4587848481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082E0AtanRatio) = q11EdgeS004G004082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082E0AtanH0 : Rat := ((8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G004082E0AtanH1 : Rat := ((2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G004082E0AtanH2 : Rat := ((1224181432016870460923958616178883468512700411256847732746599731549762876413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G004082E0AtanH3 : Rat := ((144657319894383134466558893073443592068198998396399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G004082E0AtanH4 : Rat := ((13295153052830666829798575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082E0AtanP1 : Rat := ((336773658917121329929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082E0AtanP2 : Rat := ((113416497340425575061139954374737671145041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082E0AtanP3 : Rat := ((38195688790899081066833670939650798744874300731014250173232089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082E0AtanP4 : Rat := ((12863301868970761541179681059552977161142826651121985739328190311436894100058891681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082E0AtanP5 : Rat := ((4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082E0AtanP6 : Rat := ((1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082E0AtanH6_exact : hsum (-q11EdgeS004G004082E0AtanDown ^ 2) 6 0 = q11EdgeS004G004082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge8 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (-336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082E0AtanH5_exact : hsum (-q11EdgeS004G004082E0AtanDown ^ 2) 5 1 = q11EdgeS004G004082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge8 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (-336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-336773658917121329929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH6)) = q11EdgeS004G004082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E0AtanDown ^ 2) 5 0 q11EdgeS004G004082E0AtanH6 q11EdgeS004G004082E0AtanH5 q11EdgeS004G004082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9374d72bae4adcdb : q11EdgeS004G004082E0AtanH4 = N3.frac (13295153052830666829798575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanH4_exact : hsum (-q11EdgeS004G004082E0AtanDown ^ 2) 4 2 = q11EdgeS004G004082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge8 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (-336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E0AtanH4 = N3.frac (13295153052830666829798575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9374d72bae4adcdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-336773658917121329929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-336773658917121329929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH5) = N3.frac (-336773658917121329929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-336773658917121329929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295153052830666829798575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH5)) = N3.frac (13295153052830666829798575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295153052830666829798575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295153052830666829798575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH5)) = q11EdgeS004G004082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E0AtanDown ^ 2) 4 1 q11EdgeS004G004082E0AtanH5 q11EdgeS004G004082E0AtanH4 q11EdgeS004G004082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_74dfccb4f51b04a2 : q11EdgeS004G004082E0AtanH3 = N3.frac (144657319894383134466558893073443592068198998396399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanH3_exact : hsum (-q11EdgeS004G004082E0AtanDown ^ 2) 3 3 = q11EdgeS004G004082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge8 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (-336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E0AtanH3 = N3.frac (144657319894383134466558893073443592068198998396399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74dfccb4f51b04a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E0AtanH4 = N3.frac (13295153052830666829798575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9374d72bae4adcdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-336773658917121329929 : Int) * (13295153052830666829798575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4477457339464919372272195066918125391189051175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH4) = N3.frac (-4477457339464919372272195066918125391189051175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4477457339464919372272195066918125391189051175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144657319894383134466558893073443592068198998396399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH4)) = N3.frac (144657319894383134466558893073443592068198998396399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144657319894383134466558893073443592068198998396399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144657319894383134466558893073443592068198998396399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH4)) = q11EdgeS004G004082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E0AtanDown ^ 2) 3 2 q11EdgeS004G004082E0AtanH4 q11EdgeS004G004082E0AtanH3 q11EdgeS004G004082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5752163abadbac85 : q11EdgeS004G004082E0AtanH2 = N3.frac (1224181432016870460923958616178883468512700411256847732746599731549762876413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanH2_exact : hsum (-q11EdgeS004G004082E0AtanDown ^ 2) 2 4 = q11EdgeS004G004082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge8 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (-336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E0AtanH2 = N3.frac (1224181432016870460923958616178883468512700411256847732746599731549762876413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5752163abadbac85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E0AtanH3 = N3.frac (144657319894383134466558893073443592068198998396399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74dfccb4f51b04a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-336773658917121329929 : Int) * (144657319894383134466558893073443592068198998396399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-48716774909975895453310367191812591149185855591241046334673189204525671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH3) = N3.frac (-48716774909975895453310367191812591149185855591241046334673189204525671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-48716774909975895453310367191812591149185855591241046334673189204525671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224181432016870460923958616178883468512700411256847732746599731549762876413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH3)) = N3.frac (1224181432016870460923958616178883468512700411256847732746599731549762876413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224181432016870460923958616178883468512700411256847732746599731549762876413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224181432016870460923958616178883468512700411256847732746599731549762876413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH3)) = q11EdgeS004G004082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E0AtanDown ^ 2) 2 3 q11EdgeS004G004082E0AtanH3 q11EdgeS004G004082E0AtanH2 q11EdgeS004G004082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc70f7ebc41ce9f1 : q11EdgeS004G004082E0AtanH1 = N3.frac (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanH1_exact : hsum (-q11EdgeS004G004082E0AtanDown ^ 2) 1 5 = q11EdgeS004G004082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge8 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (-336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E0AtanH1 = N3.frac (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc70f7ebc41ce9f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E0AtanH2 = N3.frac (1224181432016870460923958616178883468512700411256847732746599731549762876413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5752163abadbac85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-336773658917121329929 : Int) * (1224181432016870460923958616178883468512700411256847732746599731549762876413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-412272060038722685843207540898276720256085999765753185305104213720641562673760838214483025064677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH2) = N3.frac (-412272060038722685843207540898276720256085999765753185305104213720641562673760838214483025064677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-412272060038722685843207540898276720256085999765753185305104213720641562673760838214483025064677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH2)) = N3.frac (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH2)) = q11EdgeS004G004082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E0AtanDown ^ 2) 1 4 q11EdgeS004G004082E0AtanH2 q11EdgeS004G004082E0AtanH1 q11EdgeS004G004082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_225f402b6072eec6 : q11EdgeS004G004082E0AtanH0 = N3.frac (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanH0_exact : hsum (-q11EdgeS004G004082E0AtanDown ^ 2) 0 6 = q11EdgeS004G004082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge8 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (-336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082E0AtanH0 = N3.frac (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_225f402b6072eec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082E0AtanH1 = N3.frac (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc70f7ebc41ce9f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-336773658917121329929 : Int) * (2466652754428612422480406863084934415645867637322168196103527952820943141713966074438306727386680603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-830703673386919359997568122004739687064625343765684500927054387621054872704994885909292934610068484633655935264107667187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH1) = N3.frac (-830703673386919359997568122004739687064625343765684500927054387621054872704994885909292934610068484633655935264107667187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-830703673386919359997568122004739687064625343765684500927054387621054872704994885909292934610068484633655935264107667187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH1)) = N3.frac (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082E0AtanDown ^ 2)) * q11EdgeS004G004082E0AtanH1)) = q11EdgeS004G004082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082E0AtanDown ^ 2) 0 5 q11EdgeS004G004082E0AtanH1 q11EdgeS004G004082E0AtanH0 q11EdgeS004G004082E0AtanH1_exact hBridge33
theorem q11EdgeS004G004082E0AtanP0_exact : (q11EdgeS004G004082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08047a2d7a033e69 : q11EdgeS004G004082E0AtanP1 = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanP1_exact : (q11EdgeS004G004082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G004082E0AtanP1 = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08047a2d7a033e69
  have hBridge2 : q11EdgeS004G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge10 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (336773658917121329929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0AtanP0 * (q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336773658917121329929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (336773658917121329929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E0AtanP0 * (q11EdgeS004G004082E0AtanDown ^ 2)) = q11EdgeS004G004082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0AtanDown ^ 2) 0 q11EdgeS004G004082E0AtanP0 q11EdgeS004G004082E0AtanP1 q11EdgeS004G004082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b5f49de5901f69e : q11EdgeS004G004082E0AtanP2 = N3.frac (113416497340425575061139954374737671145041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanP2_exact : (q11EdgeS004G004082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G004082E0AtanP2 = N3.frac (113416497340425575061139954374737671145041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b5f49de5901f69e
  have hBridge2 : q11EdgeS004G004082E0AtanP1 = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08047a2d7a033e69
  have hBridge3 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge10 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336773658917121329929 : Int) * (336773658917121329929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (113416497340425575061139954374737671145041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0AtanP1 * (q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (113416497340425575061139954374737671145041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113416497340425575061139954374737671145041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (113416497340425575061139954374737671145041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E0AtanP1 * (q11EdgeS004G004082E0AtanDown ^ 2)) = q11EdgeS004G004082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0AtanDown ^ 2) 1 q11EdgeS004G004082E0AtanP1 q11EdgeS004G004082E0AtanP2 q11EdgeS004G004082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ac01a84fe490c0d : q11EdgeS004G004082E0AtanP3 = N3.frac (38195688790899081066833670939650798744874300731014250173232089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanP3_exact : (q11EdgeS004G004082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G004082E0AtanP3 = N3.frac (38195688790899081066833670939650798744874300731014250173232089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ac01a84fe490c0d
  have hBridge2 : q11EdgeS004G004082E0AtanP2 = N3.frac (113416497340425575061139954374737671145041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b5f49de5901f69e
  have hBridge3 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge10 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113416497340425575061139954374737671145041 : Int) * (336773658917121329929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (38195688790899081066833670939650798744874300731014250173232089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0AtanP2 * (q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (38195688790899081066833670939650798744874300731014250173232089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38195688790899081066833670939650798744874300731014250173232089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (38195688790899081066833670939650798744874300731014250173232089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E0AtanP2 * (q11EdgeS004G004082E0AtanDown ^ 2)) = q11EdgeS004G004082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0AtanDown ^ 2) 2 q11EdgeS004G004082E0AtanP2 q11EdgeS004G004082E0AtanP3 q11EdgeS004G004082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b1f33e71b2c1854 : q11EdgeS004G004082E0AtanP4 = N3.frac (12863301868970761541179681059552977161142826651121985739328190311436894100058891681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanP4_exact : (q11EdgeS004G004082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G004082E0AtanP4 = N3.frac (12863301868970761541179681059552977161142826651121985739328190311436894100058891681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b1f33e71b2c1854
  have hBridge2 : q11EdgeS004G004082E0AtanP3 = N3.frac (38195688790899081066833670939650798744874300731014250173232089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ac01a84fe490c0d
  have hBridge3 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge10 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38195688790899081066833670939650798744874300731014250173232089 : Int) * (336773658917121329929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12863301868970761541179681059552977161142826651121985739328190311436894100058891681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0AtanP3 * (q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (12863301868970761541179681059552977161142826651121985739328190311436894100058891681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12863301868970761541179681059552977161142826651121985739328190311436894100058891681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12863301868970761541179681059552977161142826651121985739328190311436894100058891681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E0AtanP3 * (q11EdgeS004G004082E0AtanDown ^ 2)) = q11EdgeS004G004082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0AtanDown ^ 2) 3 q11EdgeS004G004082E0AtanP3 q11EdgeS004G004082E0AtanP4 q11EdgeS004G004082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d50e194ebbccc2f9 : q11EdgeS004G004082E0AtanP5 = N3.frac (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanP5_exact : (q11EdgeS004G004082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G004082E0AtanP5 = N3.frac (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d50e194ebbccc2f9
  have hBridge2 : q11EdgeS004G004082E0AtanP4 = N3.frac (12863301868970761541179681059552977161142826651121985739328190311436894100058891681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b1f33e71b2c1854
  have hBridge3 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge10 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12863301868970761541179681059552977161142826651121985739328190311436894100058891681 : Int) * (336773658917121329929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0AtanP4 * (q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E0AtanP4 * (q11EdgeS004G004082E0AtanDown ^ 2)) = q11EdgeS004G004082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0AtanDown ^ 2) 4 q11EdgeS004G004082E0AtanP4 q11EdgeS004G004082E0AtanP5 q11EdgeS004G004082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9909fc25ebef4a0a : q11EdgeS004G004082E0AtanP6 = N3.frac (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanP6_exact : (q11EdgeS004G004082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G004082E0AtanP6 = N3.frac (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9909fc25ebef4a0a
  have hBridge2 : q11EdgeS004G004082E0AtanP5 = N3.frac (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d50e194ebbccc2f9
  have hBridge3 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18351393923 : Int) * (18351393923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (336773658917121329929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082E0AtanDown ^ 2) = (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanDown) := pow_two q11EdgeS004G004082E0AtanDown
  have hBridge10 : (q11EdgeS004G004082E0AtanDown ^ 2) = N3.frac (336773658917121329929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4332021236168728576617454948761606756237803456016913061452689974966804279661267982839283433700474420649 : Int) * (336773658917121329929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082E0AtanP5 * (q11EdgeS004G004082E0AtanDown ^ 2)) = N3.frac (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082E0AtanP5 * (q11EdgeS004G004082E0AtanDown ^ 2)) = q11EdgeS004G004082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082E0AtanDown ^ 2) 5 q11EdgeS004G004082E0AtanP5 q11EdgeS004G004082E0AtanP6 q11EdgeS004G004082E0AtanP5_exact hBridge19
def q11EdgeS004G004082E0AtanSeries : QI := ⟨((2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477 : Rat) / (45045 * 2 ^ 520)), ((2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G004082E0AtanShifted : QI := ⟨((3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G004082E0AtanPositive : QI := ⟨((19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G004082E0AtanValue : QI := ⟨((719701123685 : Rat) / 549755813888), ((359850561843 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_aa0596f73f1a146e : q11EdgeS004G004082E0AtanSeries.lo = N3.frac (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19e1e05ff521b825 : q11EdgeS004G004082E0AtanSeries.hi = N3.frac (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanSeries_exact : atser q11EdgeS004G004082E0AtanRatio = q11EdgeS004G004082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082E0AtanRatio q11EdgeS004G004082E0AtanDown q11EdgeS004G004082E0AtanUp q11EdgeS004G004082E0AtanH0 q11EdgeS004G004082E0AtanP6 q11EdgeS004G004082E0AtanSeries
    q11EdgeS004G004082E0AtanDown_exact q11EdgeS004G004082E0AtanUp_exact q11EdgeS004G004082E0AtanH0_exact q11EdgeS004G004082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E0AtanDown = N3.frac (18351393923) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082E0AtanUp = N3.frac (4587848481) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082E0AtanH0 = N3.frac (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_225f402b6072eec6
  have hBridge7 : q11EdgeS004G004082E0AtanP6 = N3.frac (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9909fc25ebef4a0a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18351393923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18351393923 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18351393923 : Int) * (8946665123897751343797762362868431404865365946809493787457307616025722955415649744505811856181067517440770834950305956880653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (164183775985813236083935339966941852931788629269450885529850288606676069655696354660420458335702592427215258412942680744090315500471719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanH0) = N3.frac (164183775985813236083935339966941852931788629269450885529850288606676069655696354660420458335702592427215258412942680744090315500471719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18351393923 : Int) * (1458910642211213705352328518573076332139206727623583943741344960846161040387661478089057646118140019158151262545856659303921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26773043893674894474857034149641545633034567931352154616655291798318912654449488413184730139769119287642000655398811406379057249472083 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanP6) = N3.frac (26773043893674894474857034149641545633034567931352154616655291798318912654449488413184730139769119287642000655398811406379057249472083) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26773043893674894474857034149641545633034567931352154616655291798318912654449488413184730139769119287642000655398811406379057249472083 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26773043893674894474857034149641545633034567931352154616655291798318912654449488413184730139769119287642000655398811406379057249472083 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanP6) / (13 : Rat)) = N3.frac (26773043893674894474857034149641545633034567931352154616655291798318912654449488413184730139769119287642000655398811406379057249472083) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((164183775985813236083935339966941852931788629269450885529850288606676069655696354660420458335702592427215258412942680744090315500471719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26773043893674894474857034149641545633034567931352154616655291798318912654449488413184730139769119287642000655398811406379057249472083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanH0) - ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanP6) / (13 : Rat))) = N3.frac (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((164183775985813236083935339966941852931788629269450885529850288606676069655696354660420458335702592427215258412942680744090315500471719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26773043893674894474857034149641545633034567931352154616655291798318912654449488413184730139769119287642000655398811406379057249472083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2580318077363961188125600129200833211976874089821154288382098730600575597115361889844221213568369877581046836075382199749716312826515042690599971109855315042667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanH0) + ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanP6) / (13 : Rat))) = N3.frac (2580318077363961188125600129200833211976874089821154288382098730600575597115361889844221213568369877581046836075382199749716312826515042690599971109855315042667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4587848481 : Int) * 1099511627776 - (18351393923 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G004082E0AtanUp - q11EdgeS004G004082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2580318077363961188125600129200833211976874089821154288382098730600575597115361889844221213568369877581046836075382199749716312826515042690599971109855315042667 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanH0) + ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G004082E0AtanUp - q11EdgeS004G004082E0AtanDown)) = N3.frac (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082E0AtanSeries.lo = N3.frac (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa0596f73f1a146e
  have hBridge52 : q11EdgeS004G004082E0AtanSeries.hi = N3.frac (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19e1e05ff521b825
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanH0) - ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanP6) / (13 : Rat))) = q11EdgeS004G004082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanH0) + ((q11EdgeS004G004082E0AtanDown * q11EdgeS004G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G004082E0AtanUp - q11EdgeS004G004082E0AtanDown)) = q11EdgeS004G004082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_13786a1479931554 : q11EdgeS004G004082E0AtanShifted.lo = N3.frac (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a88df1ca0a4d548f : q11EdgeS004G004082E0AtanShifted.hi = N3.frac (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanShifted_exact : atanS q11EdgeS004G004082E0AtanReduced = q11EdgeS004G004082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082E0AtanReduced q11EdgeS004G004082E0AtanRatio q11EdgeS004G004082E0AtanIndex q11EdgeS004G004082E0AtanSeries q11EdgeS004G004082E0AtanShifted
    q11EdgeS004G004082E0AtanIndex_exact q11EdgeS004G004082E0AtanRatio_exact q11EdgeS004G004082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082E0AtanSeries.lo = N3.frac (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa0596f73f1a146e
  have hBridge9 : q11EdgeS004G004082E0AtanSeries.hi = N3.frac (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19e1e05ff521b825
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2580318077363961188125414592006650044958163330574497272470861801044811326683868468672058863503674542626343465895513599753052953761973128927553764243116473507477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082E0AtanSeries.lo) = N3.frac (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2580318077504580351574583999263417259192907266063599891718442356091026322361686759819357555926689065993541831916276603862080074154840496755073511921477156020587 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082E0AtanSeries.hi) = N3.frac (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082E0AtanShifted.lo = N3.frac (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13786a1479931554
  have hBridge21 : q11EdgeS004G004082E0AtanShifted.hi = N3.frac (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a88df1ca0a4d548f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082E0AtanSeries.lo) = q11EdgeS004G004082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082E0AtanSeries.hi) = q11EdgeS004G004082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6069124121951c9f : q11EdgeS004G004082E0AtanPositive.lo = N3.frac (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a55d7880e84e05b5 : q11EdgeS004G004082E0AtanPositive.hi = N3.frac (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082E0AtanPositive_exact : atanP q11EdgeS004G004082E0AtanMagnitude = q11EdgeS004G004082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082E0AtanMagnitude q11EdgeS004G004082E0AtanReduced q11EdgeS004G004082E0AtanShifted q11EdgeS004G004082E0AtanPositive
    q11EdgeS004G004082E0AtanReduced_exact q11EdgeS004G004082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E0AtanMagnitude = N3.frac (748318969553056415249) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (1 : Int) * 200405774737500000000 < (748318969553056415249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547913194815556415248 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082E0AtanShifted.lo = N3.frac (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13786a1479931554
  have hBridge24 : q11EdgeS004G004082E0AtanShifted.hi = N3.frac (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a88df1ca0a4d548f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3858285754279986962471331994129134319427714437466021566785205786880928808422059218869839852133058641485131330480399192927388745916748400148915001389162290544586576348163004283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082E0AtanShifted.hi) = N3.frac (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3858285754266576473984241481104103179210304954797743447057166782732333934245653131217031521108968643217475093351725808781844747890902240874069696172582098099437402887739222149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082E0AtanShifted.lo) = N3.frac (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082E0AtanPositive.lo = N3.frac (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6069124121951c9f
  have hBridge46 : q11EdgeS004G004082E0AtanPositive.hi = N3.frac (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a55d7880e84e05b5
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082E0AtanShifted.hi) = q11EdgeS004G004082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082E0AtanShifted.lo) = q11EdgeS004G004082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082E0AtanValue_exact : atanI q11EdgeS004G004082E0AtanArgument = q11EdgeS004G004082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082E0AtanArgument q11EdgeS004G004082E0AtanMagnitude q11EdgeS004G004082E0AtanPositive q11EdgeS004G004082E0AtanValue
    q11EdgeS004G004082E0AtanMagnitude_exact q11EdgeS004G004082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E0AtanArgument = N3.frac (748318969553056415249) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (748318969553056415249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748318969553056415249 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082E0AtanPositive.lo = N3.frac (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6069124121951c9f
  have hBridge10 : q11EdgeS004G004082E0AtanPositive.hi = N3.frac (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a55d7880e84e05b5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1439402247370 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6950096560866851427243604059831670501806533768680369981193381544439139613984775996552795853799813533792140061547352580279101527489381914509575080460607094472957197164899991552 rfl
  have hInt13 : (19303087224180509967501636633736264137501718376465904991102576539791688345762642433738766095566828710001545495517453901482840469542983695258188770589452653598898343383983007877 : Int) * 1099511627776 < ((1439402247370 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7794891432401319626230808929528249879353330327720615363034104423149895071920080535918894277082221742094029007105241759581917604621558838499143272065737097527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G004082E0AtanPositive.lo) = N3.frac (1439402247370) 1099511627776 := root129_rdn_cert (1439402247370 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1439402247372 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6950096674372306662247422309485231774669226066654371194369396560929683644135032174651009234717982757872597422335665374637902987751329008562384639136123635613317128443444330495 rfl
  have hInt17 : (19303087224193920456062452086727636132986499924080982712736414864422288146660185951229519600020442990931560183300537462007815312912092826232339171466587549809091108607038510971 : Int) * 1099511627776 ≤ (1439402247372 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7794891318895864391226990679874688606490638029746614149858089406659351041769824357820680896164052518013571646316928965223116144359611744446333713390220556386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G004082E0AtanPositive.hi) = N3.frac (1439402247372) 1099511627776 := root129_rup_cert (1439402247372 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082E0AtanValue.lo = N3.frac (719701123685) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G004082E0AtanValue.hi = N3.frac (359850561843) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439402247370 : Int) * 549755813888 = (719701123685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082E0AtanPositive.lo) = q11EdgeS004G004082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1439402247372 : Int) * 274877906944 = (359850561843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082E0AtanPositive.hi) = q11EdgeS004G004082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082E0 : EV := ⟨⟨((446667460905 : Rat) / 1099511627776), ((27916716309 : Rat) / 68719476736)⟩, ⟨((915186183565 : Rat) / 1099511627776), ((1830372367163 : Rat) / 2199023255552)⟩, ⟨((719701123685 : Rat) / 549755813888), ((359850561843 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G004082E0AtU_exact : edge q11EdgeS004G004082E0U q11EdgeS004G004082Y = q11EdgeS004G004082E0 := by
  refine q11Edge082_exact q11EdgeS004G004082E0U q11EdgeS004G004082Y q11EdgeS004G004082E0LogArgument q11EdgeS004G004082E0AtanArgument q11EdgeS004G004082E0LogValue q11EdgeS004G004082E0AtanValue q11EdgeS004G004082E0
    q11EdgeS004G004082E0LogArgument_exact q11EdgeS004G004082E0AtanArgument_exact q11EdgeS004G004082E0LogValue_exact q11EdgeS004G004082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082E0U = N3.frac (748318969553056415249) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (748318969553056415249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748318969553056415249 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082E0LogValue.lo = N3.frac (915186183565) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G004082E0LogValue.hi = N3.frac (1830372367163) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (915186183565 : Int) * (1099511627776 : Int) = (915186183565 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.lo) = N3.frac (915186183565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1830372367163 : Int) * (2199023255552 : Int) = (1830372367163 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.hi) = N3.frac (1830372367163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082E0AtanValue.lo = N3.frac (719701123685) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G004082E0AtanValue.hi = N3.frac (359850561843) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((915186183565 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-184325444211 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.lo) - (1 : Rat)) = N3.frac (-184325444211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (748318969553056415249 : Int) * (-184325444211 : Int) * (370543693790598919265064058880000 : Int) = (-137934226474384907873515199173539 : Int) * 337007526277920005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.lo) - (1 : Rat))) = N3.frac (-137934226474384907873515199173539) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (719701123685 : Int) * (1157949043095621622703325184 : Int) = (901451632947135849423046875 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.lo) = N3.frac (901451632947135849423046875) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-137934226474384907873515199173539 : Int) * 1157949043095621622703325184 + (901451632947135849423046875 : Int) * 370543693790598919265064058880000) * (370543693790598919265064058880000 : Int) = (150530296068698563941859800826461 : Int) * 370543693790598919265064058880000 * 1157949043095621622703325184 := rfl
  have hBridge57 : ((q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.lo)) = N3.frac (150530296068698563941859800826461) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1830372367163 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-368650888389 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.hi) - (1 : Rat)) = N3.frac (-368650888389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (748318969553056415249 : Int) * (-368650888389 : Int) * (741087387581197838530128117760000 : Int) = (-275868452924075289751779536643861 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.hi) - (1 : Rat))) = N3.frac (-275868452924075289751779536643861) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (359850561843 : Int) * (578974521547810811351662592 : Int) = (450725816474194192757578125 : Int) * 67401505255584001 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.hi) = N3.frac (450725816474194192757578125) (578974521547810811351662592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-275868452924075289751779536643861 : Int) * 578974521547810811351662592 + (450725816474194192757578125 : Int) * 741087387581197838530128117760000) * (741087387581197838530128117760000 : Int) = (301060592162893276977920463356139 : Int) * 741087387581197838530128117760000 * 578974521547810811351662592 := rfl
  have hBridge77 : ((q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.hi)) = N3.frac (301060592162893276977920463356139) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (370543693790598919265064058880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (446667460905 : Int) * 370543693790598919265064058880000 ≤ (150530296068698563941859800826461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291337534224636779378266116980736 rfl
  have hInt80 : (150530296068698563941859800826461 : Int) * 1099511627776 < ((446667460905 : Int)+1) * 370543693790598919265064058880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79206159565962139886797941899263 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.lo))) = N3.frac (446667460905) 1099511627776 := root129_rdn_cert (446667460905 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (741087387581197838530128117760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((446667460944 : Int)-1) * 741087387581197838530128117760000 < (301060592162893276977920463356139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454666732948133107817647244836863 rfl
  have hInt84 : (301060592162893276977920463356139 : Int) * 1099511627776 ≤ (446667460944 : Int) * 741087387581197838530128117760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286420654633064730712480872923136 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.hi))) = N3.frac (446667460944) 1099511627776 := root129_rup_cert (446667460944 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082E0.g.lo = N3.frac (446667460905) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (446667460905 : Int) * 1099511627776 = (446667460905 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.lo))) = q11EdgeS004G004082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082E0.g.hi = N3.frac (27916716309) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (446667460944 : Int) * 68719476736 = (27916716309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082E0AtanValue.hi))) = q11EdgeS004G004082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082E0.l.lo = N3.frac (915186183565) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (915186183565 : Int) * 1099511627776 = (915186183565 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.lo) = q11EdgeS004G004082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082E0.l.hi = N3.frac (1830372367163) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1830372367163 : Int) * 2199023255552 = (1830372367163 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082E0LogValue.hi) = q11EdgeS004G004082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082E0.a.lo = N3.frac (719701123685) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (719701123685 : Int) * 549755813888 = (719701123685 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G004082E0AtanValue.lo = q11EdgeS004G004082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082E0.a.hi = N3.frac (359850561843) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (359850561843 : Int) * 274877906944 = (359850561843 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G004082E0AtanValue.hi = q11EdgeS004G004082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082E0_exact : edge (q11EdgeS004G004082X) q11EdgeS004G004082Y = q11EdgeS004G004082E0 := by
  rw [q11EdgeS004G004082E0U_exact]
  exact q11EdgeS004G004082E0AtU_exact

end Li2Lean.P0.Q11Data
end
