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
def q11EdgeS004G004082F03U : Rat := ((1927845311525776432749 : Rat) / 337007526277920005000)
def q11EdgeS004G004082F03LogArgument : Rat := ((3756750019720055575489280087112263719697001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082F03AtanArgument : Rat := ((642615103841925477583 : Rat) / 66801924912500000000)
theorem q11EdgeS004G004082F03U_exact : q11EdgeS004G004082X + frequencyEdge 3 = q11EdgeS004G004082F03U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 2 + (7 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (1927845311525776432749 : Int) * 337007526277920005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G004082X + frequencyEdge 3) = N3.frac (1927845311525776432749) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082F03U = N3.frac (1927845311525776432749) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1927845311525776432749 : Int) * 337007526277920005000 = (1927845311525776432749 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X + frequencyEdge 3) = q11EdgeS004G004082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082F03LogArgument_exact : q11EdgeS004G004082F03U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082F03LogArgument := by
  have hBridge1 : q11EdgeS004G004082F03U = N3.frac (1927845311525776432749) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1927845311525776432749 : Int) * (1927845311525776432749 : Int) * (113574072767962942699154789179200025000000 : Int) = (3716587545171917982295373837112263719697001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082F03U * q11EdgeS004G004082F03U) = N3.frac (3716587545171917982295373837112263719697001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03U ^ 2) = (q11EdgeS004G004082F03U * q11EdgeS004G004082F03U) := pow_two q11EdgeS004G004082F03U
  have hBridge8 : (q11EdgeS004G004082F03U ^ 2) = N3.frac (3716587545171917982295373837112263719697001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3716587545171917982295373837112263719697001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (3756750019720055575489280087112263719697001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082F03U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (3756750019720055575489280087112263719697001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082F03LogArgument = N3.frac (3756750019720055575489280087112263719697001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3756750019720055575489280087112263719697001 : Int) * 113574072767962942699154789179200025000000 = (3756750019720055575489280087112263719697001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082F03U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082F03AtanArgument_exact : q11EdgeS004G004082F03U / q11EdgeS004G004082Y = q11EdgeS004G004082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G004082F03U = N3.frac (1927845311525776432749) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1927845311525776432749 : Int) * 67401505255584001 * (66801924912500000000 : Int) = (642615103841925477583 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082F03U / q11EdgeS004G004082Y) = N3.frac (642615103841925477583) (66801924912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082F03AtanArgument = N3.frac (642615103841925477583) (66801924912500000000) := rfl
  have hInt10 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (642615103841925477583 : Int) * 66801924912500000000 = (642615103841925477583 : Int) * 66801924912500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082F03U / q11EdgeS004G004082Y) = q11EdgeS004G004082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082F03LogK : Int := 5
def q11EdgeS004G004082F03LogDown : Rat := ((284133835843 : Rat) / 274877906944)
def q11EdgeS004G004082F03LogUp : Rat := ((1136535343373 : Rat) / 1099511627776)
def q11EdgeS004G004082F03LogY : Rat := ((9255928899 : Rat) / 559011742787)
theorem q11EdgeS004G004082F03LogK_exact : logRed q11EdgeS004G004082F03LogArgument = q11EdgeS004G004082F03LogK := by
  have hBridge1 : q11EdgeS004G004082F03LogArgument = N3.frac (3756750019720055575489280087112263719697001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (50275509284712740846530885302190239303001 : Int) * 3756750019720055575489280087112263719697001 + (-1662989764245363266779099142303008305756206 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082F03LogArgument.num = (3756750019720055575489280087112263719697001 : Int) ∧ q11EdgeS004G004082F03LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (50275509284712740846530885302190239303001) (-1662989764245363266779099142303008305756206) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3756750019720055575489280087112263719697001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3756750019720055575489280087112263719697001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3756750019720055575489280087112263719697001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3634370328574814166372953253734400800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3756750019720055575489280087112263719697001 : Int) * 1 * (3634370328574814166372953253734400800000000 : Int) = (3756750019720055575489280087112263719697001 : Int) * 113574072767962942699154789179200025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082F03LogArgument / pow2z (5 : Int)) = N3.frac (3756750019720055575489280087112263719697001) (3634370328574814166372953253734400800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3634370328574814166372953253734400800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634370328574814166372953253734400799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3756750019720055575489280087112263719697001 : Int) * 3 ≤ (4 : Int) * 3634370328574814166372953253734400800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3267231255139089939023972753600812040908997 rfl
  have hBridge42 : (q11EdgeS004G004082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3634370328574814166372953253734400800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634370328574814166372953253734400799999999 rfl
  have hInt45 : (2 : Int) * 3634370328574814166372953253734400800000000 ≤ (3756750019720055575489280087112263719697001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4001509402010538393721933753867989559091003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G004082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3756750019720055575489280087112263719697001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G004082F03LogDown_exact : rdn (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK) = q11EdgeS004G004082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogArgument = N3.frac (3756750019720055575489280087112263719697001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634370328574814166372953253734400800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3756750019720055575489280087112263719697001 : Int) * 1 * (3634370328574814166372953253734400800000000 : Int) = (3756750019720055575489280087112263719697001 : Int) * 113574072767962942699154789179200025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK) = N3.frac (3756750019720055575489280087112263719697001) (3634370328574814166372953253734400800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3634370328574814166372953253734400800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1136535343372 : Int) * 3634370328574814166372953253734400800000000 ≤ (3756750019720055575489280087112263719697001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2133523669628434172456307179566665415499776 rfl
  have hInt18 : (3756750019720055575489280087112263719697001 : Int) * 1099511627776 < ((1136535343372 : Int)+1) * 3634370328574814166372953253734400800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500846658946379993916646074167735384500223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK)) = N3.frac (1136535343372) 1099511627776 := root129_rdn_cert (1136535343372 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F03LogDown = N3.frac (284133835843) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1136535343372 : Int) * 274877906944 = (284133835843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK)) = q11EdgeS004G004082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F03LogUp_exact : rup (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK) = q11EdgeS004G004082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogArgument = N3.frac (3756750019720055575489280087112263719697001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634370328574814166372953253734400800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3756750019720055575489280087112263719697001 : Int) * 1 * (3634370328574814166372953253734400800000000 : Int) = (3756750019720055575489280087112263719697001 : Int) * 113574072767962942699154789179200025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK) = N3.frac (3756750019720055575489280087112263719697001) (3634370328574814166372953253734400800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3634370328574814166372953253734400800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1136535343373 : Int)-1) * 3634370328574814166372953253734400800000000 < (3756750019720055575489280087112263719697001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133523669628434172456307179566665415499775 rfl
  have hInt18 : (3756750019720055575489280087112263719697001 : Int) * 1099511627776 ≤ (1136535343373 : Int) * 3634370328574814166372953253734400800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1500846658946379993916646074167735384500224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK)) = N3.frac (1136535343373) 1099511627776 := root129_rup_cert (1136535343373 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F03LogUp = N3.frac (1136535343373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1136535343373 : Int) * 1099511627776 = (1136535343373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082F03LogArgument / pow2z q11EdgeS004G004082F03LogK)) = q11EdgeS004G004082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F03LogY_exact : logCoordinate q11EdgeS004G004082F03LogDown = q11EdgeS004G004082F03LogY := by
  have hBridge1 : q11EdgeS004G004082F03LogDown = N3.frac (284133835843) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((284133835843 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (9255928899 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082F03LogDown - (1 : Rat)) = N3.frac (9255928899) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((284133835843 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (559011742787 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082F03LogDown + (1 : Rat)) = N3.frac (559011742787) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9255928899 : Int) * 274877906944 * (559011742787 : Int) = (9255928899 : Int) * 274877906944 * (559011742787 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082F03LogDown - (1 : Rat)) / (q11EdgeS004G004082F03LogDown + (1 : Rat))) = N3.frac (9255928899) (559011742787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082F03LogDown = ((q11EdgeS004G004082F03LogDown - (1 : Rat)) / (q11EdgeS004G004082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082F03LogDown = N3.frac (9255928899) (559011742787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt23 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9255928899 : Int) * 559011742787 = (9255928899 : Int) * 559011742787 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082F03LogDown = q11EdgeS004G004082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082F03LogH0 : Rat := ((163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204 : Rat) / 163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695)
def q11EdgeS004G004082F03LogH1 : Rat := ((524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127 : Rat) / 1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965)
def q11EdgeS004G004082F03LogH2 : Rat := ((335740185909351810858689673751652444242134028317613806412145199672965024 : Rat) / 1678372190710177131090184911766440624397334807636533540222126074798142495)
def q11EdgeS004G004082F03LogH3 : Rat := ((1074407485597035084574369069312343779658533324135 : Rat) / 7519248690266624864057324130885388040231086786397)
def q11EdgeS004G004082F03LogH4 : Rat := ((3438206464289399601970868 : Rat) / 30936918728802145606209531)
def q11EdgeS004G004082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F03LogP1 : Rat := ((85672219783343352201 : Rat) / 312494128573759046527369)
def q11EdgeS004G004082F03LogP2 : Rat := ((7339729242605488057543215475499931544401 : Rat) / 97652580393073050182562651050459584938066062161)
def q11EdgeS004G004082F03LogP3 : Rat := ((628810896822729612618016764536793664759507258156102412576601 : Rat) / 30515858012912311474366998395753465898133360138846064367675019541784409)
def q11EdgeS004G004082F03LogP4 : Rat := ((53871625354758131367630050396295020465757134509811358165682477160037169034448801 : Rat) / 9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921)
def q11EdgeS004G004082F03LogP5 : Rat := ((4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001 : Rat) / 2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849)
def q11EdgeS004G004082F03LogP6 : Rat := ((395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201 : Rat) / 931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281)
theorem q11EdgeS004G004082F03LogH6_exact : hsum (q11EdgeS004G004082F03LogY ^ 2) 6 0 = q11EdgeS004G004082F03LogH6 := by
  have hBridge1 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt2 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge6 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge8 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082F03LogH5_exact : hsum (q11EdgeS004G004082F03LogY ^ 2) 5 1 = q11EdgeS004G004082F03LogH5 := by
  have hBridge1 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt2 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge6 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge8 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85672219783343352201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 312494128573759046527369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH6)) = q11EdgeS004G004082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 5 0 q11EdgeS004G004082F03LogH6 q11EdgeS004G004082F03LogH5 q11EdgeS004G004082F03LogH6_exact hBridge32
theorem q11EdgeS004G004082F03LogH4_exact : hsum (q11EdgeS004G004082F03LogY ^ 2) 4 2 = q11EdgeS004G004082F03LogH4 := by
  have hBridge1 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt2 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge6 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge8 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogH4 = N3.frac (3438206464289399601970868) (30936918728802145606209531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3437435414311349511801059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85672219783343352201 : Int) * (1 : Int) * (3437435414311349511801059 : Int) = (85672219783343352201 : Int) * 312494128573759046527369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH5) = N3.frac (85672219783343352201) (3437435414311349511801059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3437435414311349511801059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30936918728802145606209531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3437435414311349511801059 + (85672219783343352201 : Int) * 9) * (30936918728802145606209531 : Int) = (3438206464289399601970868 : Int) * 9 * 3437435414311349511801059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH5)) = N3.frac (3438206464289399601970868) (30936918728802145606209531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30936918728802145606209531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30936918728802145606209531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3438206464289399601970868 : Int) * 30936918728802145606209531 = (3438206464289399601970868 : Int) * 30936918728802145606209531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH5)) = q11EdgeS004G004082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 4 1 q11EdgeS004G004082F03LogH5 q11EdgeS004G004082F03LogH4 q11EdgeS004G004082F03LogH5_exact hBridge32
theorem q11EdgeS004G004082F03LogH3_exact : hsum (q11EdgeS004G004082F03LogY ^ 2) 3 3 = q11EdgeS004G004082F03LogH3 := by
  have hBridge1 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt2 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge6 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge8 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogH3 = N3.frac (1074407485597035084574369069312343779658533324135) (7519248690266624864057324130885388040231086786397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F03LogH4 = N3.frac (3438206464289399601970868) (30936918728802145606209531) := rfl
  have hInt19 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30936918728802145606209531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074178384323803552008189161555055434318726683771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85672219783343352201 : Int) * (3438206464289399601970868 : Int) * (1074178384323803552008189161555055434318726683771 : Int) = (32728753318790366597129679612620762829520052 : Int) * 312494128573759046527369 * 30936918728802145606209531 := rfl
  have hBridge23 : ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH4) = N3.frac (32728753318790366597129679612620762829520052) (1074178384323803552008189161555055434318726683771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1074178384323803552008189161555055434318726683771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7519248690266624864057324130885388040231086786397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1074178384323803552008189161555055434318726683771 + (32728753318790366597129679612620762829520052 : Int) * 7) * (7519248690266624864057324130885388040231086786397 : Int) = (1074407485597035084574369069312343779658533324135 : Int) * 7 * 1074178384323803552008189161555055434318726683771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH4)) = N3.frac (1074407485597035084574369069312343779658533324135) (7519248690266624864057324130885388040231086786397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7519248690266624864057324130885388040231086786397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7519248690266624864057324130885388040231086786397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1074407485597035084574369069312343779658533324135 : Int) * 7519248690266624864057324130885388040231086786397 = (1074407485597035084574369069312343779658533324135 : Int) * 7519248690266624864057324130885388040231086786397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH4)) = q11EdgeS004G004082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 3 2 q11EdgeS004G004082F03LogH4 q11EdgeS004G004082F03LogH3 q11EdgeS004G004082F03LogH4_exact hBridge32
theorem q11EdgeS004G004082F03LogH2_exact : hsum (q11EdgeS004G004082F03LogY ^ 2) 2 4 = q11EdgeS004G004082F03LogH2 := by
  have hBridge1 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt2 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge6 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge8 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogH2 = N3.frac (335740185909351810858689673751652444242134028317613806412145199672965024) (1678372190710177131090184911766440624397334807636533540222126074798142495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F03LogH3 = N3.frac (1074407485597035084574369069312343779658533324135) (7519248690266624864057324130885388040231086786397) := rfl
  have hInt19 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7519248690266624864057324130885388040231086786397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335674438142035426218036982353288124879466961527306708044425214959628499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85672219783343352201 : Int) * (1074407485597035084574369069312343779658533324135 : Int) * (335674438142035426218036982353288124879466961527306708044425214959628499 : Int) = (13149553463276928130538279672863872533413358061419673543996942667305 : Int) * 312494128573759046527369 * 7519248690266624864057324130885388040231086786397 := rfl
  have hBridge23 : ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH3) = N3.frac (13149553463276928130538279672863872533413358061419673543996942667305) (335674438142035426218036982353288124879466961527306708044425214959628499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335674438142035426218036982353288124879466961527306708044425214959628499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1678372190710177131090184911766440624397334807636533540222126074798142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 335674438142035426218036982353288124879466961527306708044425214959628499 + (13149553463276928130538279672863872533413358061419673543996942667305 : Int) * 5) * (1678372190710177131090184911766440624397334807636533540222126074798142495 : Int) = (335740185909351810858689673751652444242134028317613806412145199672965024 : Int) * 5 * 335674438142035426218036982353288124879466961527306708044425214959628499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH3)) = N3.frac (335740185909351810858689673751652444242134028317613806412145199672965024) (1678372190710177131090184911766440624397334807636533540222126074798142495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1678372190710177131090184911766440624397334807636533540222126074798142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1678372190710177131090184911766440624397334807636533540222126074798142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335740185909351810858689673751652444242134028317613806412145199672965024 : Int) * 1678372190710177131090184911766440624397334807636533540222126074798142495 = (335740185909351810858689673751652444242134028317613806412145199672965024 : Int) * 1678372190710177131090184911766440624397334807636533540222126074798142495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH3)) = q11EdgeS004G004082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 2 3 q11EdgeS004G004082F03LogH3 q11EdgeS004G004082F03LogH2 q11EdgeS004G004082F03LogH3_exact hBridge32
theorem q11EdgeS004G004082F03LogH1_exact : hsum (q11EdgeS004G004082F03LogY ^ 2) 1 5 = q11EdgeS004G004082F03LogH1 := by
  have hBridge1 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt2 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge6 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge8 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogH1 = N3.frac (524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127) (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F03LogH2 = N3.frac (335740185909351810858689673751652444242134028317613806412145199672965024) (1678372190710177131090184911766440624397334807636533540222126074798142495) := rfl
  have hInt19 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1678372190710177131090184911766440624397334807636533540222126074798142495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (524481455158407731165491780429167640969427540439641459414395273003429056336078646443481379445655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85672219783343352201 : Int) * (335740185909351810858689673751652444242134028317613806412145199672965024 : Int) * (524481455158407731165491780429167640969427540439641459414395273003429056336078646443481379445655 : Int) = (28763606997326545186750832815785801161999861137087322248616367254390277226839166813186417824 : Int) * 312494128573759046527369 * 1678372190710177131090184911766440624397334807636533540222126074798142495 := rfl
  have hBridge23 : ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH2) = N3.frac (28763606997326545186750832815785801161999861137087322248616367254390277226839166813186417824) (524481455158407731165491780429167640969427540439641459414395273003429056336078646443481379445655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (524481455158407731165491780429167640969427540439641459414395273003429056336078646443481379445655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 524481455158407731165491780429167640969427540439641459414395273003429056336078646443481379445655 + (28763606997326545186750832815785801161999861137087322248616367254390277226839166813186417824 : Int) * 3) * (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 : Int) = (524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127 : Int) * 3 * 524481455158407731165491780429167640969427540439641459414395273003429056336078646443481379445655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH2)) = N3.frac (524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127) (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127 : Int) * 1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 = (524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127 : Int) * 1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH2)) = q11EdgeS004G004082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 1 4 q11EdgeS004G004082F03LogH2 q11EdgeS004G004082F03LogH1 q11EdgeS004G004082F03LogH2_exact hBridge32
theorem q11EdgeS004G004082F03LogH0_exact : hsum (q11EdgeS004G004082F03LogY ^ 2) 0 6 = q11EdgeS004G004082F03LogH0 := by
  have hBridge1 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt2 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge6 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge8 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F03LogH0 = N3.frac (163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204) (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F03LogH1 = N3.frac (524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127) (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965) := rfl
  have hInt19 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85672219783343352201 : Int) * (524567745979399710801052032927614998372913540023052721381141122105192227167759163943920938699127 : Int) * (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) = (14980294408266719368103334847985296586410885759427830305170334088986840898515318069914021950728447849700590777409509 : Int) * 312494128573759046527369 * 1573444365475223193496475341287502922908282621318924378243185819010287169008235939330444138336965 := rfl
  have hBridge23 : ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH1) = N3.frac (14980294408266719368103334847985296586410885759427830305170334088986840898515318069914021950728447849700590777409509) (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 + (14980294408266719368103334847985296586410885759427830305170334088986840898515318069914021950728447849700590777409509 : Int) * 1) * (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) = (163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204 : Int) * 1 * 163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH1)) = N3.frac (163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204) (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204 : Int) * 163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 = (163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204 : Int) * 163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F03LogY ^ 2) * q11EdgeS004G004082F03LogH1)) = q11EdgeS004G004082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 0 5 q11EdgeS004G004082F03LogH1 q11EdgeS004G004082F03LogH0 q11EdgeS004G004082F03LogH1_exact hBridge32
theorem q11EdgeS004G004082F03LogP0_exact : (q11EdgeS004G004082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F03LogP0 := by
  have hBridge1 : q11EdgeS004G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082F03LogP1_exact : (q11EdgeS004G004082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F03LogP1 := by
  have hBridge1 : q11EdgeS004G004082F03LogP1 = N3.frac (85672219783343352201) (312494128573759046527369) := rfl
  have hBridge2 : q11EdgeS004G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt4 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge8 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge10 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (85672219783343352201 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 1 * 312494128573759046527369 := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogP0 * (q11EdgeS004G004082F03LogY ^ 2)) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85672219783343352201 : Int) * 312494128573759046527369 = (85672219783343352201 : Int) * 312494128573759046527369 := rfl
  have hBridge19 : (q11EdgeS004G004082F03LogP0 * (q11EdgeS004G004082F03LogY ^ 2)) = q11EdgeS004G004082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 0 q11EdgeS004G004082F03LogP0 q11EdgeS004G004082F03LogP1 q11EdgeS004G004082F03LogP0_exact hBridge19
theorem q11EdgeS004G004082F03LogP2_exact : (q11EdgeS004G004082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F03LogP2 := by
  have hBridge1 : q11EdgeS004G004082F03LogP2 = N3.frac (7339729242605488057543215475499931544401) (97652580393073050182562651050459584938066062161) := rfl
  have hBridge2 : q11EdgeS004G004082F03LogP1 = N3.frac (85672219783343352201) (312494128573759046527369) := rfl
  have hBridge3 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt4 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge8 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge10 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge9.trans hBridge8
  have hInt11 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97652580393073050182562651050459584938066062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85672219783343352201 : Int) * (85672219783343352201 : Int) * (97652580393073050182562651050459584938066062161 : Int) = (7339729242605488057543215475499931544401 : Int) * 312494128573759046527369 * 312494128573759046527369 := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogP1 * (q11EdgeS004G004082F03LogY ^ 2)) = N3.frac (7339729242605488057543215475499931544401) (97652580393073050182562651050459584938066062161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97652580393073050182562651050459584938066062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97652580393073050182562651050459584938066062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7339729242605488057543215475499931544401 : Int) * 97652580393073050182562651050459584938066062161 = (7339729242605488057543215475499931544401 : Int) * 97652580393073050182562651050459584938066062161 := rfl
  have hBridge19 : (q11EdgeS004G004082F03LogP1 * (q11EdgeS004G004082F03LogY ^ 2)) = q11EdgeS004G004082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 1 q11EdgeS004G004082F03LogP1 q11EdgeS004G004082F03LogP2 q11EdgeS004G004082F03LogP1_exact hBridge19
theorem q11EdgeS004G004082F03LogP3_exact : (q11EdgeS004G004082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F03LogP3 := by
  have hBridge1 : q11EdgeS004G004082F03LogP3 = N3.frac (628810896822729612618016764536793664759507258156102412576601) (30515858012912311474366998395753465898133360138846064367675019541784409) := rfl
  have hBridge2 : q11EdgeS004G004082F03LogP2 = N3.frac (7339729242605488057543215475499931544401) (97652580393073050182562651050459584938066062161) := rfl
  have hBridge3 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt4 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge8 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge10 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge9.trans hBridge8
  have hInt11 : (97652580393073050182562651050459584938066062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30515858012912311474366998395753465898133360138846064367675019541784409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7339729242605488057543215475499931544401 : Int) * (85672219783343352201 : Int) * (30515858012912311474366998395753465898133360138846064367675019541784409 : Int) = (628810896822729612618016764536793664759507258156102412576601 : Int) * 97652580393073050182562651050459584938066062161 * 312494128573759046527369 := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogP2 * (q11EdgeS004G004082F03LogY ^ 2)) = N3.frac (628810896822729612618016764536793664759507258156102412576601) (30515858012912311474366998395753465898133360138846064367675019541784409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30515858012912311474366998395753465898133360138846064367675019541784409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30515858012912311474366998395753465898133360138846064367675019541784409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (628810896822729612618016764536793664759507258156102412576601 : Int) * 30515858012912311474366998395753465898133360138846064367675019541784409 = (628810896822729612618016764536793664759507258156102412576601 : Int) * 30515858012912311474366998395753465898133360138846064367675019541784409 := rfl
  have hBridge19 : (q11EdgeS004G004082F03LogP2 * (q11EdgeS004G004082F03LogY ^ 2)) = q11EdgeS004G004082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 2 q11EdgeS004G004082F03LogP2 q11EdgeS004G004082F03LogP3 q11EdgeS004G004082F03LogP2_exact hBridge19
theorem q11EdgeS004G004082F03LogP4_exact : (q11EdgeS004G004082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F03LogP4 := by
  have hBridge1 : q11EdgeS004G004082F03LogP4 = N3.frac (53871625354758131367630050396295020465757134509811358165682477160037169034448801) (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921) := rfl
  have hBridge2 : q11EdgeS004G004082F03LogP3 = N3.frac (628810896822729612618016764536793664759507258156102412576601) (30515858012912311474366998395753465898133360138846064367675019541784409) := rfl
  have hBridge3 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt4 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge8 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge10 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge9.trans hBridge8
  have hInt11 : (30515858012912311474366998395753465898133360138846064367675019541784409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (628810896822729612618016764536793664759507258156102412576601 : Int) * (85672219783343352201 : Int) * (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 : Int) = (53871625354758131367630050396295020465757134509811358165682477160037169034448801 : Int) * 30515858012912311474366998395753465898133360138846064367675019541784409 * 312494128573759046527369 := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogP3 * (q11EdgeS004G004082F03LogY ^ 2)) = N3.frac (53871625354758131367630050396295020465757134509811358165682477160037169034448801) (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53871625354758131367630050396295020465757134509811358165682477160037169034448801 : Int) * 9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 = (53871625354758131367630050396295020465757134509811358165682477160037169034448801 : Int) * 9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 := rfl
  have hBridge19 : (q11EdgeS004G004082F03LogP3 * (q11EdgeS004G004082F03LogY ^ 2)) = q11EdgeS004G004082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 3 q11EdgeS004G004082F03LogP3 q11EdgeS004G004082F03LogP4 q11EdgeS004G004082F03LogP3_exact hBridge19
theorem q11EdgeS004G004082F03LogP5_exact : (q11EdgeS004G004082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F03LogP5 := by
  have hBridge1 : q11EdgeS004G004082F03LogP5 = N3.frac (4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001) (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849) := rfl
  have hBridge2 : q11EdgeS004G004082F03LogP4 = N3.frac (53871625354758131367630050396295020465757134509811358165682477160037169034448801) (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921) := rfl
  have hBridge3 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt4 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge8 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge10 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge9.trans hBridge8
  have hInt11 : (9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53871625354758131367630050396295020465757134509811358165682477160037169034448801 : Int) * (85672219783343352201 : Int) * (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 : Int) = (4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001 : Int) * 9536026457425595112099850553257593472171409826175299262079914054607801024292339026245115989921 * 312494128573759046527369 := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogP4 * (q11EdgeS004G004082F03LogY ^ 2)) = N3.frac (4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001) (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001 : Int) * 2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 = (4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001 : Int) * 2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 := rfl
  have hBridge19 : (q11EdgeS004G004082F03LogP4 * (q11EdgeS004G004082F03LogY ^ 2)) = q11EdgeS004G004082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 4 q11EdgeS004G004082F03LogP4 q11EdgeS004G004082F03LogP5 q11EdgeS004G004082F03LogP4_exact hBridge19
theorem q11EdgeS004G004082F03LogP6_exact : (q11EdgeS004G004082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F03LogP6 := by
  have hBridge1 : q11EdgeS004G004082F03LogP6 = N3.frac (395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201) (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281) := rfl
  have hBridge2 : q11EdgeS004G004082F03LogP5 = N3.frac (4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001) (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849) := rfl
  have hBridge3 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hInt4 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge8 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge10 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge9.trans hBridge8
  have hInt11 : (2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4615301727478770916470991659614476160208137070747110403905477697367568411168450568762617223645161001 : Int) * (85672219783343352201 : Int) * (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 : Int) = (395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201 : Int) * 2979952277869521917308978851897301210317332089431081180209635970805326023361327316007093318716212936356279149854647849 * 312494128573759046527369 := rfl
  have hBridge15 : (q11EdgeS004G004082F03LogP5 * (q11EdgeS004G004082F03LogY ^ 2)) = N3.frac (395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201) (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201 : Int) * 931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 = (395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201 : Int) * 931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 := rfl
  have hBridge19 : (q11EdgeS004G004082F03LogP5 * (q11EdgeS004G004082F03LogY ^ 2)) = q11EdgeS004G004082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03LogY ^ 2) 5 q11EdgeS004G004082F03LogP5 q11EdgeS004G004082F03LogP6 q11EdgeS004G004082F03LogP5_exact hBridge19
def q11EdgeS004G004082F03LogPositive : QI := ⟨((120219716913 : Rat) / 34359738368), ((1923515470609 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082F03LogPositive_exact : logPos q11EdgeS004G004082F03LogArgument q11EdgeS004G004082F03LogK = q11EdgeS004G004082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082F03LogArgument q11EdgeS004G004082F03LogK q11EdgeS004G004082F03LogDown q11EdgeS004G004082F03LogUp q11EdgeS004G004082F03LogY q11EdgeS004G004082F03LogH0 q11EdgeS004G004082F03LogP6 q11EdgeS004G004082F03LogPositive
    q11EdgeS004G004082F03LogDown_exact q11EdgeS004G004082F03LogUp_exact q11EdgeS004G004082F03LogY_exact q11EdgeS004G004082F03LogH0_exact q11EdgeS004G004082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F03LogDown = N3.frac (284133835843) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G004082F03LogUp = N3.frac (1136535343373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082F03LogY = N3.frac (9255928899) (559011742787) := rfl
  have hBridge7 : q11EdgeS004G004082F03LogH0 = N3.frac (163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204) (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695) := rfl
  have hBridge8 : q11EdgeS004G004082F03LogP6 = N3.frac (395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201) (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (284133835843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284133835842 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (559011742787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559011742786 rfl
  have hInt15 : (0 : Int) * 559011742787 ≤ (9255928899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9255928899 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G004082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9255928899 : Int) * (163912355577231972171361940189199551864039675804468892741835148728381918125771517698460046551342439947445053832783041204 : Int) * (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 : Int) = (1517161108890465237647672762385921659776214154161174697675683299408993297489380507336266312671455777154728714985467264677211354396 : Int) * 559011742787 * 163897375282823705451993836854351566567453264918709464911529978394292931284873002380390132529391711499595353242005631695 := rfl
  have hBridge21 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0) = N3.frac (1517161108890465237647672762385921659776214154161174697675683299408993297489380507336266312671455777154728714985467264677211354396) (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1517161108890465237647672762385921659776214154161174697675683299408993297489380507336266312671455777154728714985467264677211354396 : Int) * (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 : Int) = (3034322217780930475295345524771843319552428308322349395351366598817986594978761014672532625342911554309457429970934529354422708792 : Int) * 1 * 91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) = N3.frac (3034322217780930475295345524771843319552428308322349395351366598817986594978761014672532625342911554309457429970934529354422708792) (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (520561568047514636640714593338847596819850088803688553587222199808365850624390688338892649672264522142551478611795482281415610186079510888850003239696147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9255928899 : Int) * (395403143963005506429020070381396428784746711351105755016906699918050026221259175482595057622973844152351358055692713201 : Int) * (520561568047514636640714593338847596819850088803688553587222199808365850624390688338892649672264522142551478611795482281415610186079510888850003239696147 : Int) = (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699 : Int) * 559011742787 * 931217590264224526973835713473150784579548995125729388387825977271058478968528831708619922186859258103908025753097447483899039487887835479281 := rfl
  have hBridge31 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) = N3.frac (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699) (520561568047514636640714593338847596819850088803688553587222199808365850624390688338892649672264522142551478611795482281415610186079510888850003239696147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (559011742787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (9255928899 : Int) * (9255928899 : Int) * (312494128573759046527369 : Int) = (85672219783343352201 : Int) * 559011742787 * 559011742787 := rfl
  have hBridge36 : (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) = N3.frac (85672219783343352201) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G004082F03LogY ^ 2) = (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogY) := pow_two q11EdgeS004G004082F03LogY
  have hBridge38 : (q11EdgeS004G004082F03LogY ^ 2) = N3.frac (85672219783343352201) (312494128573759046527369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 312494128573759046527369 - (85672219783343352201 : Int) * 1) * (312494128573759046527369 : Int) = (312408456353975703175168 : Int) * 1 * 312494128573759046527369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2)) = N3.frac (312408456353975703175168) (312494128573759046527369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (520561568047514636640714593338847596819850088803688553587222199808365850624390688338892649672264522142551478611795482281415610186079510888850003239696147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (312494128573759046527369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (520418852837881499542236776559292259262848324137583687123321200309265043502751008587081213308379157353169398780904582380407694385515306879677554579472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312408456353975703175168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699 : Int) * 312494128573759046527369 * (520418852837881499542236776559292259262848324137583687123321200309265043502751008587081213308379157353169398780904582380407694385515306879677554579472384 : Int) = (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699 : Int) * 520561568047514636640714593338847596819850088803688553587222199808365850624390688338892649672264522142551478611795482281415610186079510888850003239696147 * (312408456353975703175168 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))) = N3.frac (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699) (520418852837881499542236776559292259262848324137583687123321200309265043502751008587081213308379157353169398780904582380407694385515306879677554579472384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (520418852837881499542236776559292259262848324137583687123321200309265043502751008587081213308379157353169398780904582380407694385515306879677554579472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699 : Int) * (260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 : Int) = (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699 : Int) * 1 * 520418852837881499542236776559292259262848324137583687123321200309265043502751008587081213308379157353169398780904582380407694385515306879677554579472384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2)))) = N3.frac (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699) (260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G004082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G004082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G004082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G004082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1136535343373 : Int) * 274877906944 - (284133835843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G004082F03LogUp - q11EdgeS004G004082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1136535343372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (284133835843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1136535343372 : Int) = (1 : Int) * 1099511627776 * (284133835843 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G004082F03LogUp - q11EdgeS004G004082F03LogDown) / q11EdgeS004G004082F03LogDown) = N3.frac (1) (1136535343372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3034322217780930475295345524771843319552428308322349395351366598817986594978761014672532625342911554309457429970934529354422708792 : Int) * 260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 - (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699 : Int) * 91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965) * (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) = (43088541824432389851318299001770887617496236486070430516446822808685179529907034439339188053695951492180530058606245897135024458776348418357004718779553 : Int) * 91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 * 260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) = N3.frac (43088541824432389851318299001770887617496236486070430516446822808685179529907034439339188053695951492180530058606245897135024458776348418357004718779553) (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G004082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((43088541824432389851318299001770887617496236486070430516446822808685179529907034439339188053695951492180530058606245897135024458776348418357004718779553 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960) * (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 : Int) = (86825834250634490334683876343837480312357304173003742307855452398843005963027238243925128334517281862346701797209291110948934922808272484602117261240599199693128913757 : Int) * 1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) + ((q11EdgeS004G004082F03LogK : Rat) * L2.lo)) = N3.frac (86825834250634490334683876343837480312357304173003742307855452398843005963027238243925128334517281862346701797209291110948934922808272484602117261240599199693128913757) (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3034322217780930475295345524771843319552428308322349395351366598817986594978761014672532625342911554309457429970934529354422708792 : Int) * 260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 + (3659823386962640053852497161694181157164132535989911093466200957358200169429060570518263865367053850410871093829582635580854695699 : Int) * 91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965) * (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) = (43088541824432389851354897235640514018034761457687372328018464134045078640841696448912770055390242097885712697259916435639133169714644244712813265736543 : Int) * 91620557395066256611196228303934019111675693014380985863106597992790147372151692230627087498233161146381507661100458749090794833965 * 260209426418940749771118388279646129631424162068791843561660600154632521751375504293540606654189578676584699390452291190203847192757653439838777289736192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) = N3.frac (43088541824432389851354897235640514018034761457687372328018464134045078640841696448912770055390242097885712697259916435639133169714644244712813265736543) (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1136535343372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((43088541824432389851354897235640514018034761457687372328018464134045078640841696448912770055390242097885712697259916435639133169714644244712813265736543 : Int) * 1136535343372 + (1 : Int) * 1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960) * (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) = (43088541825577138353618462396071733183137150287437149995669088110674260230196904963107422736936716658981398180624007909511423851017748342302705411216223 : Int) * 1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 * 1136535343372 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) + ((q11EdgeS004G004082F03LogUp - q11EdgeS004G004082F03LogDown) / q11EdgeS004G004082F03LogDown)) = N3.frac (43088541825577138353618462396071733183137150287437149995669088110674260230196904963107422736936716658981398180624007909511423851017748342302705411216223) (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G004082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((43088541825577138353618462396071733183137150287437149995669088110674260230196904963107422736936716658981398180624007909511423851017748342302705411216223 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960) * (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 : Int) = (86825834250656324679715717603884903948029279757193307446100231401103383404230000571646419833216949845862238740423183122196398471029912255180516859786734364640561802403 : Int) * 1301047132094703748855591941398230648157120810343959217808303000773162608756877521467703033270947893382923496952261455951019235963788267199193886448680960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) + ((q11EdgeS004G004082F03LogUp - q11EdgeS004G004082F03LogDown) / q11EdgeS004G004082F03LogDown)) + ((q11EdgeS004G004082F03LogK : Rat) * L2.hi)) = N3.frac (86825834250656324679715717603884903948029279757193307446100231401103383404230000571646419833216949845862238740423183122196398471029912255180516859786734364640561802403) (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3847030941216 : Int) * 24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 ≤ (86825834250634490334683876343837480312357304173003742307855452398843005963027238243925128334517281862346701797209291110948934922808272484602117261240599199693128913757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12313473167165409231250666971359193931269722367038932798280809921632837355526199516236753801724765532658799629153588961989951888305966049033292524995051647569789714432 rfl
  have hInt114 : (86825834250634490334683876343837480312357304173003742307855452398843005963027238243925128334517281862346701797209291110948934922808272484602117261240599199693128913757 : Int) * 1099511627776 < ((3847030941216 : Int)+1) * 24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12502031519089163615268649537853884532420478635920494421268426390721490967015562291542616187116251110539661845308185023892220428508232772972816454204948352430210285567 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) + ((q11EdgeS004G004082F03LogK : Rat) * L2.lo))) = N3.frac (3847030941216) 1099511627776 := root129_rdn_cert (3847030941216 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3847030941218 : Int)-1) * 24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 < (86825834250656324679715717603884903948029279757193307446100231401103383404230000571646419833216949845862238740423183122196398471029912255180516859786734364640561802403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11505084728293438769913027074895969625576816269178937887424357374277447253472422296719915718803308309230020377672961232507593748047102849473181790861244515250998345727 rfl
  have hInt118 : (86825834250656324679715717603884903948029279757193307446100231401103383404230000571646419833216949845862238740423183122196398471029912255180516859786734364640561802403 : Int) * 1099511627776 ≤ (3847030941218 : Int) * 24815504686254572846519316509213078463690201002959427219549236312354328322541761807779369988841016643198461474461773985882172316814198822006108979200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13310419957961134076606289434317108838113384733780489332124878938076881069069339511059454270037708333968441096788812753374578568767095972532927188338755484749001654272 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) + ((q11EdgeS004G004082F03LogUp - q11EdgeS004G004082F03LogDown) / q11EdgeS004G004082F03LogDown)) + ((q11EdgeS004G004082F03LogK : Rat) * L2.hi))) = N3.frac (3847030941218) 1099511627776 := root129_rup_cert (3847030941218 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G004082F03LogPositive.lo = N3.frac (120219716913) (34359738368) := rfl
  have hBridge121 : q11EdgeS004G004082F03LogPositive.hi = N3.frac (1923515470609) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3847030941216 : Int) * 34359738368 = (120219716913 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) + ((q11EdgeS004G004082F03LogK : Rat) * L2.lo))) = q11EdgeS004G004082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3847030941218 : Int) * 549755813888 = (1923515470609 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082F03LogY * q11EdgeS004G004082F03LogP6) / ((1 : Rat) - (q11EdgeS004G004082F03LogY ^ 2))))) + ((q11EdgeS004G004082F03LogUp - q11EdgeS004G004082F03LogDown) / q11EdgeS004G004082F03LogDown)) + ((q11EdgeS004G004082F03LogK : Rat) * L2.hi))) = q11EdgeS004G004082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G004082F03LogValue : QI := ⟨((120219716913 : Rat) / 34359738368), ((1923515470609 : Rat) / 549755813888)⟩
theorem q11EdgeS004G004082F03LogValue_exact : logI q11EdgeS004G004082F03LogArgument = q11EdgeS004G004082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082F03LogArgument q11EdgeS004G004082F03LogK q11EdgeS004G004082F03LogPositive q11EdgeS004G004082F03LogValue q11EdgeS004G004082F03LogK_exact q11EdgeS004G004082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F03LogArgument = N3.frac (3756750019720055575489280087112263719697001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (3756750019720055575489280087112263719697001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3756750019720055575489280087112263719697000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F03LogPositive.lo = N3.frac (120219716913) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G004082F03LogPositive.hi = N3.frac (1923515470609) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G004082F03LogValue.lo = N3.frac (120219716913) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G004082F03LogValue.hi = N3.frac (1923515470609) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120219716913 : Int) * 34359738368 = (120219716913 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G004082F03LogPositive.lo = q11EdgeS004G004082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1923515470609 : Int) * 549755813888 = (1923515470609 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G004082F03LogPositive.hi = q11EdgeS004G004082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082F03AtanMagnitude : Rat := ((642615103841925477583 : Rat) / 66801924912500000000)
def q11EdgeS004G004082F03AtanReduced : Rat := ((66801924912500000000 : Rat) / 642615103841925477583)
def q11EdgeS004G004082F03AtanRatio : Rat := ((66801924912500000000 : Rat) / 642615103841925477583)
def q11EdgeS004G004082F03AtanDown : Rat := ((114297800907 : Rat) / 1099511627776)
def q11EdgeS004G004082F03AtanUp : Rat := ((28574450227 : Rat) / 274877906944)
def q11EdgeS004G004082F03AtanIndex : Nat := 0
theorem q11EdgeS004G004082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082F03AtanArgument = q11EdgeS004G004082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082F03AtanArgument = N3.frac (642615103841925477583) (66801924912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (0 : Int) * 66801924912500000000 ≤ (642615103841925477583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 642615103841925477583 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082F03AtanMagnitude = N3.frac (642615103841925477583) (66801924912500000000) := rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (642615103841925477583 : Int) * 66801924912500000000 = (642615103841925477583 : Int) * 66801924912500000000 := rfl
  have hBridge11 : q11EdgeS004G004082F03AtanArgument = q11EdgeS004G004082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082F03AtanMagnitude = q11EdgeS004G004082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G004082F03AtanMagnitude = N3.frac (642615103841925477583) (66801924912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (1 : Int) * 66801924912500000000 < (642615103841925477583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575813178929425477582 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 66801924912500000000 * (642615103841925477583 : Int) = (66801924912500000000 : Int) * 1 * (642615103841925477583 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082F03AtanMagnitude) = N3.frac (66801924912500000000) (642615103841925477583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082F03AtanReduced = N3.frac (66801924912500000000) (642615103841925477583) := rfl
  have hInt14 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (66801924912500000000 : Int) * 642615103841925477583 = (66801924912500000000 : Int) * 642615103841925477583 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082F03AtanMagnitude) = q11EdgeS004G004082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082F03AtanIndex_exact : atIdx q11EdgeS004G004082F03AtanReduced = q11EdgeS004G004082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G004082F03AtanReduced = N3.frac (66801924912500000000) (642615103841925477583) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (642615103841925477583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642615103841925477582 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (66801924912500000000 : Int) * 8 < (1 : Int) * 642615103841925477583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108199704541925477582 rfl
  have hBridge13 : q11EdgeS004G004082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G004082F03AtanIndex]
theorem q11EdgeS004G004082F03AtanRatio_exact : (q11EdgeS004G004082F03AtanReduced - (q11EdgeS004G004082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082F03AtanReduced * ((q11EdgeS004G004082F03AtanIndex : Rat) / 4)) = q11EdgeS004G004082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G004082F03AtanReduced = N3.frac (66801924912500000000) (642615103841925477583) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G004082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G004082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G004082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((66801924912500000000 : Int) * 1 - (0 : Int) * 642615103841925477583) * (642615103841925477583 : Int) = (66801924912500000000 : Int) * 642615103841925477583 * 1 := rfl
  have hBridge16 : (q11EdgeS004G004082F03AtanReduced - ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (66801924912500000000) (642615103841925477583) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66801924912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 642615103841925477583 * 1 := rfl
  have hBridge22 : (q11EdgeS004G004082F03AtanReduced * ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082F03AtanReduced * ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (66801924912500000000 : Int) * 1 * (642615103841925477583 : Int) = (66801924912500000000 : Int) * 642615103841925477583 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082F03AtanReduced - ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F03AtanReduced * ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (66801924912500000000) (642615103841925477583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082F03AtanRatio = N3.frac (66801924912500000000) (642615103841925477583) := rfl
  have hInt35 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (642615103841925477583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (66801924912500000000 : Int) * 642615103841925477583 = (66801924912500000000 : Int) * 642615103841925477583 := rfl
  have hBridge38 : ((q11EdgeS004G004082F03AtanReduced - ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F03AtanReduced * ((q11EdgeS004G004082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082F03AtanDown_exact : rdn q11EdgeS004G004082F03AtanRatio = q11EdgeS004G004082F03AtanDown := by
  have hBridge1 : q11EdgeS004G004082F03AtanRatio = N3.frac (66801924912500000000) (642615103841925477583) := rfl
  have hInt2 : 0 < (642615103841925477583 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114297800907 : Int) * 642615103841925477583 ≤ (66801924912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357472333287374432219 rfl
  have hInt4 : (66801924912500000000 : Int) * 1099511627776 < ((114297800907 : Int)+1) * 642615103841925477583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285142770554551045363 rfl
  have hBridge5 : (rdn q11EdgeS004G004082F03AtanRatio) = N3.frac (114297800907) 1099511627776 := root129_rdn_cert (114297800907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114297800907 : Int) * 1099511627776 = (114297800907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082F03AtanRatio) = q11EdgeS004G004082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082F03AtanUp_exact : rup q11EdgeS004G004082F03AtanRatio = q11EdgeS004G004082F03AtanUp := by
  have hBridge1 : q11EdgeS004G004082F03AtanRatio = N3.frac (66801924912500000000) (642615103841925477583) := rfl
  have hInt2 : 0 < (642615103841925477583 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114297800908 : Int)-1) * 642615103841925477583 < (66801924912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357472333287374432218 rfl
  have hInt4 : (66801924912500000000 : Int) * 1099511627776 ≤ (114297800908 : Int) * 642615103841925477583 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285142770554551045364 rfl
  have hBridge5 : (rup q11EdgeS004G004082F03AtanRatio) = N3.frac (114297800908) 1099511627776 := root129_rup_cert (114297800908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F03AtanUp = N3.frac (28574450227) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114297800908 : Int) * 274877906944 = (28574450227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082F03AtanRatio) = q11EdgeS004G004082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082F03AtanH0 : Rat := ((990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G004082F03AtanH1 : Rat := ((817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G004082F03AtanH2 : Rat := ((135005854927646912791124189060787626019698836899512717759653368556740560357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G004082F03AtanH3 : Rat := ((15942591446217006390373488654952317572418711715671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G004082F03AtanH4 : Rat := ((13180608130131335031564095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F03AtanP1 : Rat := ((13063987292176210022649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082F03AtanP2 : Rat := ((170667763970141504257250186325097961092977201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082F03AtanP3 : Rat := ((2229601499690057449613113153640616929628569566111066925383050625449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082F03AtanP4 : Rat := ((29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082F03AtanP5 : Rat := ((380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082F03AtanP6 : Rat := ((4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082F03AtanH6_exact : hsum (-q11EdgeS004G004082F03AtanDown ^ 2) 6 0 = q11EdgeS004G004082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge8 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (-13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082F03AtanH5_exact : hsum (-q11EdgeS004G004082F03AtanDown ^ 2) 5 1 = q11EdgeS004G004082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge8 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (-13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13063987292176210022649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH6)) = q11EdgeS004G004082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F03AtanDown ^ 2) 5 0 q11EdgeS004G004082F03AtanH6 q11EdgeS004G004082F03AtanH5 q11EdgeS004G004082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3136dd1bf3d9ce19 : q11EdgeS004G004082F03AtanH4 = N3.frac (13180608130131335031564095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanH4_exact : hsum (-q11EdgeS004G004082F03AtanDown ^ 2) 4 2 = q11EdgeS004G004082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge8 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (-13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F03AtanH4 = N3.frac (13180608130131335031564095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3136dd1bf3d9ce19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13063987292176210022649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13063987292176210022649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH5) = N3.frac (-13063987292176210022649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13063987292176210022649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13180608130131335031564095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH5)) = N3.frac (13180608130131335031564095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13180608130131335031564095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13180608130131335031564095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH5)) = q11EdgeS004G004082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F03AtanDown ^ 2) 4 1 q11EdgeS004G004082F03AtanH5 q11EdgeS004G004082F03AtanH4 q11EdgeS004G004082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d4527826cad6075a : q11EdgeS004G004082F03AtanH3 = N3.frac (15942591446217006390373488654952317572418711715671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanH3_exact : hsum (-q11EdgeS004G004082F03AtanDown ^ 2) 3 3 = q11EdgeS004G004082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge8 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (-13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F03AtanH3 = N3.frac (15942591446217006390373488654952317572418711715671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4527826cad6075a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F03AtanH4 = N3.frac (13180608130131335031564095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3136dd1bf3d9ce19
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13063987292176210022649 : Int) * (13180608130131335031564095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19132366346132244266720643560970806256649465295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH4) = N3.frac (-19132366346132244266720643560970806256649465295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19132366346132244266720643560970806256649465295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15942591446217006390373488654952317572418711715671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH4)) = N3.frac (15942591446217006390373488654952317572418711715671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15942591446217006390373488654952317572418711715671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15942591446217006390373488654952317572418711715671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH4)) = q11EdgeS004G004082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F03AtanDown ^ 2) 3 2 q11EdgeS004G004082F03AtanH4 q11EdgeS004G004082F03AtanH3 q11EdgeS004G004082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ef4f1819a3c7dc3 : q11EdgeS004G004082F03AtanH2 = N3.frac (135005854927646912791124189060787626019698836899512717759653368556740560357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanH2_exact : hsum (-q11EdgeS004G004082F03AtanDown ^ 2) 2 4 = q11EdgeS004G004082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge8 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (-13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F03AtanH2 = N3.frac (135005854927646912791124189060787626019698836899512717759653368556740560357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ef4f1819a3c7dc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F03AtanH3 = N3.frac (15942591446217006390373488654952317572418711715671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4527826cad6075a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13063987292176210022649 : Int) * (15942591446217006390373488654952317572418711715671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-208273812057736117357943699283419939803484631981988403142061788558232479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH3) = N3.frac (-208273812057736117357943699283419939803484631981988403142061788558232479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-208273812057736117357943699283419939803484631981988403142061788558232479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135005854927646912791124189060787626019698836899512717759653368556740560357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH3)) = N3.frac (135005854927646912791124189060787626019698836899512717759653368556740560357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135005854927646912791124189060787626019698836899512717759653368556740560357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135005854927646912791124189060787626019698836899512717759653368556740560357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH3)) = q11EdgeS004G004082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F03AtanDown ^ 2) 2 3 q11EdgeS004G004082F03AtanH3 q11EdgeS004G004082F03AtanH2 q11EdgeS004G004082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9652045667b78a21 : q11EdgeS004G004082F03AtanH1 = N3.frac (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanH1_exact : hsum (-q11EdgeS004G004082F03AtanDown ^ 2) 1 5 = q11EdgeS004G004082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge8 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (-13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F03AtanH1 = N3.frac (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9652045667b78a21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F03AtanH2 = N3.frac (135005854927646912791124189060787626019698836899512717759653368556740560357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ef4f1819a3c7dc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13063987292176210022649 : Int) * (135005854927646912791124189060787626019698836899512717759653368556740560357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1763714773144164232920826927043133882992767292541124899574716410083743126056579381826123921525693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH2) = N3.frac (-1763714773144164232920826927043133882992767292541124899574716410083743126056579381826123921525693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1763714773144164232920826927043133882992767292541124899574716410083743126056579381826123921525693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH2)) = N3.frac (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH2)) = q11EdgeS004G004082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F03AtanDown ^ 2) 1 4 q11EdgeS004G004082F03AtanH2 q11EdgeS004G004082F03AtanH1 q11EdgeS004G004082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f4ee513d90031b3 : q11EdgeS004G004082F03AtanH0 = N3.frac (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanH0_exact : hsum (-q11EdgeS004G004082F03AtanDown ^ 2) 0 6 = q11EdgeS004G004082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge8 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (-13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F03AtanH0 = N3.frac (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f4ee513d90031b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F03AtanH1 = N3.frac (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9652045667b78a21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13063987292176210022649 : Int) * (817063864510117889023320876094148162473062939229687941730886869781303365047376873613362031706004681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3558037314285521583231179185815572543392996633592850564090669457846069249254262878150463299153331855584155197649436673323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH1) = N3.frac (-3558037314285521583231179185815572543392996633592850564090669457846069249254262878150463299153331855584155197649436673323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3558037314285521583231179185815572543392996633592850564090669457846069249254262878150463299153331855584155197649436673323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH1)) = N3.frac (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F03AtanDown ^ 2)) * q11EdgeS004G004082F03AtanH1)) = q11EdgeS004G004082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F03AtanDown ^ 2) 0 5 q11EdgeS004G004082F03AtanH1 q11EdgeS004G004082F03AtanH0 q11EdgeS004G004082F03AtanH1_exact hBridge33
theorem q11EdgeS004G004082F03AtanP0_exact : (q11EdgeS004G004082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d5c714a2024f2af5 : q11EdgeS004G004082F03AtanP1 = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanP1_exact : (q11EdgeS004G004082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G004082F03AtanP1 = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5c714a2024f2af5
  have hBridge2 : q11EdgeS004G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge10 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13063987292176210022649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03AtanP0 * (q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13063987292176210022649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13063987292176210022649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F03AtanP0 * (q11EdgeS004G004082F03AtanDown ^ 2)) = q11EdgeS004G004082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03AtanDown ^ 2) 0 q11EdgeS004G004082F03AtanP0 q11EdgeS004G004082F03AtanP1 q11EdgeS004G004082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c66016240fd3d28 : q11EdgeS004G004082F03AtanP2 = N3.frac (170667763970141504257250186325097961092977201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanP2_exact : (q11EdgeS004G004082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G004082F03AtanP2 = N3.frac (170667763970141504257250186325097961092977201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c66016240fd3d28
  have hBridge2 : q11EdgeS004G004082F03AtanP1 = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5c714a2024f2af5
  have hBridge3 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge10 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13063987292176210022649 : Int) * (13063987292176210022649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (170667763970141504257250186325097961092977201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03AtanP1 * (q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (170667763970141504257250186325097961092977201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170667763970141504257250186325097961092977201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (170667763970141504257250186325097961092977201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F03AtanP1 * (q11EdgeS004G004082F03AtanDown ^ 2)) = q11EdgeS004G004082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03AtanDown ^ 2) 1 q11EdgeS004G004082F03AtanP1 q11EdgeS004G004082F03AtanP2 q11EdgeS004G004082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_faff9d94b4478e98 : q11EdgeS004G004082F03AtanP3 = N3.frac (2229601499690057449613113153640616929628569566111066925383050625449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanP3_exact : (q11EdgeS004G004082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G004082F03AtanP3 = N3.frac (2229601499690057449613113153640616929628569566111066925383050625449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_faff9d94b4478e98
  have hBridge2 : q11EdgeS004G004082F03AtanP2 = N3.frac (170667763970141504257250186325097961092977201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c66016240fd3d28
  have hBridge3 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge10 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170667763970141504257250186325097961092977201 : Int) * (13063987292176210022649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2229601499690057449613113153640616929628569566111066925383050625449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03AtanP2 * (q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (2229601499690057449613113153640616929628569566111066925383050625449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2229601499690057449613113153640616929628569566111066925383050625449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2229601499690057449613113153640616929628569566111066925383050625449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F03AtanP2 * (q11EdgeS004G004082F03AtanDown ^ 2)) = q11EdgeS004G004082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03AtanDown ^ 2) 2 q11EdgeS004G004082F03AtanP2 q11EdgeS004G004082F03AtanP3 q11EdgeS004G004082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54b9b2626df448fa : q11EdgeS004G004082F03AtanP4 = N3.frac (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanP4_exact : (q11EdgeS004G004082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G004082F03AtanP4 = N3.frac (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54b9b2626df448fa
  have hBridge2 : q11EdgeS004G004082F03AtanP3 = N3.frac (2229601499690057449613113153640616929628569566111066925383050625449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_faff9d94b4478e98
  have hBridge3 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge10 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2229601499690057449613113153640616929628569566111066925383050625449 : Int) * (13063987292176210022649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03AtanP3 * (q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F03AtanP3 * (q11EdgeS004G004082F03AtanDown ^ 2)) = q11EdgeS004G004082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03AtanDown ^ 2) 3 q11EdgeS004G004082F03AtanP3 q11EdgeS004G004082F03AtanP4 q11EdgeS004G004082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a0b49f5bcb8a1a79 : q11EdgeS004G004082F03AtanP5 = N3.frac (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanP5_exact : (q11EdgeS004G004082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G004082F03AtanP5 = N3.frac (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0b49f5bcb8a1a79
  have hBridge2 : q11EdgeS004G004082F03AtanP4 = N3.frac (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54b9b2626df448fa
  have hBridge3 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge10 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29127485658567930591254269945395500948798104017789115256167588808829689937819081905794401 : Int) * (13063987292176210022649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03AtanP4 * (q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F03AtanP4 * (q11EdgeS004G004082F03AtanDown ^ 2)) = q11EdgeS004G004082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03AtanDown ^ 2) 4 q11EdgeS004G004082F03AtanP4 q11EdgeS004G004082F03AtanP5 q11EdgeS004G004082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed82ff0e82843c60 : q11EdgeS004G004082F03AtanP6 = N3.frac (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanP6_exact : (q11EdgeS004G004082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G004082F03AtanP6 = N3.frac (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed82ff0e82843c60
  have hBridge2 : q11EdgeS004G004082F03AtanP5 = N3.frac (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0b49f5bcb8a1a79
  have hBridge3 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114297800907 : Int) * (114297800907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063987292176210022649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F03AtanDown ^ 2) = (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanDown) := pow_two q11EdgeS004G004082F03AtanDown
  have hBridge10 : (q11EdgeS004G004082F03AtanDown ^ 2) = N3.frac (13063987292176210022649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (380521102496576251070488506637774333177468474777541558540799582719027449000912354807531943653036509484547388249 : Int) * (13063987292176210022649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F03AtanP5 * (q11EdgeS004G004082F03AtanDown ^ 2)) = N3.frac (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F03AtanP5 * (q11EdgeS004G004082F03AtanDown ^ 2)) = q11EdgeS004G004082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F03AtanDown ^ 2) 5 q11EdgeS004G004082F03AtanP5 q11EdgeS004G004082F03AtanP6 q11EdgeS004G004082F03AtanP5_exact hBridge19
def q11EdgeS004G004082F03AtanSeries : QI := ⟨((1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Rat) / (5005 * 2 ^ 520)), ((1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G004082F03AtanShifted : QI := ⟨((1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Rat) / (5005 * 2 ^ 520)), ((1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G004082F03AtanPositive : QI := ⟨((480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673 : Rat) / (95462799072265625 * 2 ^ 520)), ((480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G004082F03AtanValue : QI := ⟨((1613220087497 : Rat) / 1099511627776), ((1613220087499 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b771ad21f0e8927d : q11EdgeS004G004082F03AtanSeries.lo = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_463fe6081f662706 : q11EdgeS004G004082F03AtanSeries.hi = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanSeries_exact : atser q11EdgeS004G004082F03AtanRatio = q11EdgeS004G004082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082F03AtanRatio q11EdgeS004G004082F03AtanDown q11EdgeS004G004082F03AtanUp q11EdgeS004G004082F03AtanH0 q11EdgeS004G004082F03AtanP6 q11EdgeS004G004082F03AtanSeries
    q11EdgeS004G004082F03AtanDown_exact q11EdgeS004G004082F03AtanUp_exact q11EdgeS004G004082F03AtanH0_exact q11EdgeS004G004082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F03AtanDown = N3.frac (114297800907) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082F03AtanUp = N3.frac (28574450227) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082F03AtanH0 = N3.frac (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f4ee513d90031b3
  have hBridge7 : q11EdgeS004G004082F03AtanP6 = N3.frac (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed82ff0e82843c60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114297800907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114297800907 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (114297800907 : Int) * (990608165749174285434297702035343999073543733605658201875713182810303265227229597054262997713699733247238566011858348276437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (113224334905647578976213348776603357083365094114616966406681879327487337357233904599285985788297448297071882225555562492386062825328359 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanH0) = N3.frac (113224334905647578976213348776603357083365094114616966406681879327487337357233904599285985788297448297071882225555562492386062825328359) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114297800907 : Int) * (4971122847420153249583207398594027826044358537312578039855913895427290454208586675403095876229628144945057105590622130306870086451601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (568188409498667614700290519974989584180436121448278775626351557386083262029594640075076086432726751525573875508542604896082847955558969189402107 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanP6) = N3.frac (568188409498667614700290519974989584180436121448278775626351557386083262029594640075076086432726751525573875508542604896082847955558969189402107) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (568188409498667614700290519974989584180436121448278775626351557386083262029594640075076086432726751525573875508542604896082847955558969189402107 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (568188409498667614700290519974989584180436121448278775626351557386083262029594640075076086432726751525573875508542604896082847955558969189402107 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanP6) / (13 : Rat)) = N3.frac (568188409498667614700290519974989584180436121448278775626351557386083262029594640075076086432726751525573875508542604896082847955558969189402107) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((113224334905647578976213348776603357083365094114616966406681879327487337357233904599285985788297448297071882225555562492386062825328359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (568188409498667614700290519974989584180436121448278775626351557386083262029594640075076086432726751525573875508542604896082847955558969189402107 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanH0) - ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanP6) / (13 : Rat))) = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((113224334905647578976213348776603357083365094114616966406681879327487337357233904599285985788297448297071882225555562492386062825328359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (568188409498667614700290519974989584180436121448278775626351557386083262029594640075076086432726751525573875508542604896082847955558969189402107 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1779437684389925219103353756740546503538999046591490675666593811003668497930337066182205500837914428408048684148812834165716215739816192187345809548037007998587 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanH0) + ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanP6) / (13 : Rat))) = N3.frac (1779437684389925219103353756740546503538999046591490675666593811003668497930337066182205500837914428408048684148812834165716215739816192187345809548037007998587) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28574450227 : Int) * 1099511627776 - (114297800907 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G004082F03AtanUp - q11EdgeS004G004082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1779437684389925219103353756740546503538999046591490675666593811003668497930337066182205500837914428408048684148812834165716215739816192187345809548037007998587 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanH0) + ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F03AtanUp - q11EdgeS004G004082F03AtanDown)) = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082F03AtanSeries.lo = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b771ad21f0e8927d
  have hBridge52 : q11EdgeS004G004082F03AtanSeries.hi = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_463fe6081f662706
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanH0) - ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanP6) / (13 : Rat))) = q11EdgeS004G004082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanH0) + ((q11EdgeS004G004082F03AtanDown * q11EdgeS004G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F03AtanUp - q11EdgeS004G004082F03AtanDown)) = q11EdgeS004G004082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_98a218acc0273767 : q11EdgeS004G004082F03AtanShifted.lo = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4005e7b7ca131c02 : q11EdgeS004G004082F03AtanShifted.hi = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanShifted_exact : atanS q11EdgeS004G004082F03AtanReduced = q11EdgeS004G004082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082F03AtanReduced q11EdgeS004G004082F03AtanRatio q11EdgeS004G004082F03AtanIndex q11EdgeS004G004082F03AtanSeries q11EdgeS004G004082F03AtanShifted
    q11EdgeS004G004082F03AtanIndex_exact q11EdgeS004G004082F03AtanRatio_exact q11EdgeS004G004082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F03AtanSeries.lo = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b771ad21f0e8927d
  have hBridge5 : q11EdgeS004G004082F03AtanSeries.hi = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_463fe6081f662706
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G004082F03AtanSeries.lo) = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G004082F03AtanSeries.hi) = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G004082F03AtanShifted.lo = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98a218acc0273767
  have hBridge17 : q11EdgeS004G004082F03AtanShifted.hi = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4005e7b7ca131c02
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G004082F03AtanSeries.lo) = q11EdgeS004G004082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G004082F03AtanSeries.hi) = q11EdgeS004G004082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G004082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d7577d3c907d132d : q11EdgeS004G004082F03AtanPositive.lo = N3.frac (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48432a0c99665066 : q11EdgeS004G004082F03AtanPositive.hi = N3.frac (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F03AtanPositive_exact : atanP q11EdgeS004G004082F03AtanMagnitude = q11EdgeS004G004082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082F03AtanMagnitude q11EdgeS004G004082F03AtanReduced q11EdgeS004G004082F03AtanShifted q11EdgeS004G004082F03AtanPositive
    q11EdgeS004G004082F03AtanReduced_exact q11EdgeS004G004082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F03AtanMagnitude = N3.frac (642615103841925477583) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (1 : Int) * 66801924912500000000 < (642615103841925477583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575813178929425477582 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082F03AtanShifted.lo = N3.frac (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98a218acc0273767
  have hBridge24 : q11EdgeS004G004082F03AtanShifted.hi = N3.frac (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4005e7b7ca131c02
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1779437684405549570597685297858611397674113843951762409370631991613718578513262051734998427766616560453881461464467767955978855887407909305620647415994990329467 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F03AtanShifted.hi) = N3.frac (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1779437684389487714028039782677227279838618304611671739853078636346436207231149782070442712965056619821495484550138142281574637934046208394420029141761168376197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F03AtanShifted.lo) = N3.frac (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082F03AtanPositive.lo = N3.frac (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7577d3c907d132d
  have hBridge46 : q11EdgeS004G004082F03AtanPositive.hi = N3.frac (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48432a0c99665066
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F03AtanShifted.hi) = q11EdgeS004G004082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F03AtanShifted.lo) = q11EdgeS004G004082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082F03AtanValue_exact : atanI q11EdgeS004G004082F03AtanArgument = q11EdgeS004G004082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082F03AtanArgument q11EdgeS004G004082F03AtanMagnitude q11EdgeS004G004082F03AtanPositive q11EdgeS004G004082F03AtanValue
    q11EdgeS004G004082F03AtanMagnitude_exact q11EdgeS004G004082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F03AtanArgument = N3.frac (642615103841925477583) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (0 : Int) * 66801924912500000000 ≤ (642615103841925477583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 642615103841925477583 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F03AtanPositive.lo = N3.frac (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7577d3c907d132d
  have hBridge10 : q11EdgeS004G004082F03AtanPositive.hi = N3.frac (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48432a0c99665066
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1613220087497 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110196005158658181304204174463806974179719612351174038260882487681588312029415273560955145986288995177203369837374576886743204555175259315352408880101881848901416527748661248 rfl
  have hInt13 : (480757096953862495746727387827975756210041776927204082360377215248123158018418245814095031001311454244486497755675926529861440436707325475449893996595862756807084469118218673 : Int) * 1099511627776 < ((1613220087497 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 217470394691745619884116114188635700957166256457736747166394978264834680990692649382860190255534010953600387243794186221279442825067868529285776731594655751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS004G004082F03AtanPositive.lo) = N3.frac (1613220087497) 1099511627776 := root129_rdn_cert (1613220087497 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1613220087499 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119371153397071777987680372358155330701799157434450520056610036618950955798710581993213879191105042340799543382315691289666301475526711349794222633325224127319828135344603135 rfl
  have hInt17 : (480757096954168851350051158272917627317032716507903938205802576203558443209327831646645362572581884084280075034158479550215857056001446362202787580829724231015436224813420111 : Int) * 1099511627776 ≤ (1613220087499 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 208295246453332023200639916294287344435086711374460265370667429327472037221397340950601457050717963790004213698853071818356345904716416494843962978371313472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS004G004082F03AtanPositive.hi) = N3.frac (1613220087499) 1099511627776 := root129_rup_cert (1613220087499 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082F03AtanValue.lo = N3.frac (1613220087497) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G004082F03AtanValue.hi = N3.frac (1613220087499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613220087497 : Int) * 1099511627776 = (1613220087497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082F03AtanPositive.lo) = q11EdgeS004G004082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613220087499 : Int) * 1099511627776 = (1613220087499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082F03AtanPositive.hi) = q11EdgeS004G004082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082F03 : EV := ⟨⟨((2836510192599 : Rat) / 549755813888), ((2836510192603 : Rat) / 549755813888)⟩, ⟨((120219716913 : Rat) / 68719476736), ((1923515470609 : Rat) / 1099511627776)⟩, ⟨((1613220087497 : Rat) / 1099511627776), ((1613220087499 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G004082F03AtU_exact : edge q11EdgeS004G004082F03U q11EdgeS004G004082Y = q11EdgeS004G004082F03 := by
  refine q11Edge082_exact q11EdgeS004G004082F03U q11EdgeS004G004082Y q11EdgeS004G004082F03LogArgument q11EdgeS004G004082F03AtanArgument q11EdgeS004G004082F03LogValue q11EdgeS004G004082F03AtanValue q11EdgeS004G004082F03
    q11EdgeS004G004082F03LogArgument_exact q11EdgeS004G004082F03AtanArgument_exact q11EdgeS004G004082F03LogValue_exact q11EdgeS004G004082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F03U = N3.frac (1927845311525776432749) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (1927845311525776432749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1927845311525776432749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082F03LogValue.lo = N3.frac (120219716913) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G004082F03LogValue.hi = N3.frac (1923515470609) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (120219716913 : Int) * (68719476736 : Int) = (120219716913 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.lo) = N3.frac (120219716913) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1923515470609 : Int) * (1099511627776 : Int) = (1923515470609 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.hi) = N3.frac (1923515470609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082F03AtanValue.lo = N3.frac (1613220087497) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G004082F03AtanValue.hi = N3.frac (1613220087499) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((120219716913 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (51500240177 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.lo) - (1 : Rat)) = N3.frac (51500240177) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23158980861912432454066503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1927845311525776432749 : Int) * (51500240177 : Int) * (23158980861912432454066503680000 : Int) = (99284496567680872612979788356573 : Int) * 337007526277920005000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.lo) - (1 : Rat))) = N3.frac (99284496567680872612979788356573) (23158980861912432454066503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (1613220087497 : Int) * (2315898086191243245406650368 : Int) = (2020616384105836388793984375 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.lo) = N3.frac (2020616384105836388793984375) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23158980861912432454066503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23158980861912432454066503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((99284496567680872612979788356573 : Int) * 2315898086191243245406650368 + (2020616384105836388793984375 : Int) * 23158980861912432454066503680000) * (23158980861912432454066503680000 : Int) = (119490660408739236500919632106573 : Int) * 23158980861912432454066503680000 * 2315898086191243245406650368 := rfl
  have hBridge57 : ((q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.lo)) = N3.frac (119490660408739236500919632106573) (23158980861912432454066503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1923515470609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (824003842833 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.hi) - (1 : Rat)) = N3.frac (824003842833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1927845311525776432749 : Int) * (824003842833 : Int) * (370543693790598919265064058880000 : Int) = (1588551945084821807119202390137917 : Int) * 337007526277920005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.hi) - (1 : Rat))) = N3.frac (1588551945084821807119202390137917) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (1613220087499 : Int) * (2315898086191243245406650368 : Int) = (2020616384108341460978203125 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.hi) = N3.frac (2020616384108341460978203125) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1588551945084821807119202390137917 : Int) * 2315898086191243245406650368 + (2020616384108341460978203125 : Int) * 370543693790598919265064058880000) * (370543693790598919265064058880000 : Int) = (1911850566542156440875714890137917 : Int) * 370543693790598919265064058880000 * 2315898086191243245406650368 := rfl
  have hBridge77 : ((q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.hi)) = N3.frac (1911850566542156440875714890137917) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23158980861912432454066503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5673020385198 : Int) * 23158980861912432454066503680000 ≤ (119490660408739236500919632106573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2537813532066070230466610331648 rfl
  have hInt80 : (119490660408739236500919632106573 : Int) * 1099511627776 < ((5673020385198 : Int)+1) * 23158980861912432454066503680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20621167329846362223599893348351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.lo))) = N3.frac (5673020385198) 1099511627776 := root129_rdn_cert (5673020385198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (370543693790598919265064058880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5673020385206 : Int)-1) * 370543693790598919265064058880000 < (1911850566542156440875714890137917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7184455749578956803728937582591 rfl
  have hInt84 : (1911850566542156440875714890137917 : Int) * 1099511627776 ≤ (5673020385206 : Int) * 370543693790598919265064058880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363359238041019962461335121297408 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.hi))) = N3.frac (5673020385206) 1099511627776 := root129_rup_cert (5673020385206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082F03.g.lo = N3.frac (2836510192599) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5673020385198 : Int) * 549755813888 = (2836510192599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.lo))) = q11EdgeS004G004082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082F03.g.hi = N3.frac (2836510192603) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5673020385206 : Int) * 549755813888 = (2836510192603 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F03AtanValue.hi))) = q11EdgeS004G004082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082F03.l.lo = N3.frac (120219716913) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (120219716913 : Int) * 68719476736 = (120219716913 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.lo) = q11EdgeS004G004082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082F03.l.hi = N3.frac (1923515470609) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1923515470609 : Int) * 1099511627776 = (1923515470609 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F03LogValue.hi) = q11EdgeS004G004082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082F03.a.lo = N3.frac (1613220087497) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1613220087497 : Int) * 1099511627776 = (1613220087497 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G004082F03AtanValue.lo = q11EdgeS004G004082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082F03.a.hi = N3.frac (1613220087499) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1613220087499 : Int) * 1099511627776 = (1613220087499 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G004082F03AtanValue.hi = q11EdgeS004G004082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082F03_exact : edge (q11EdgeS004G004082X + frequencyEdge 3) q11EdgeS004G004082Y = q11EdgeS004G004082F03 := by
  rw [q11EdgeS004G004082F03U_exact]
  exact q11EdgeS004G004082F03AtU_exact

end Li2Lean.P0.Q11Data
end
