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
def q11EdgeS004G004082F00U : Rat := ((916822732692016417749 : Rat) / 337007526277920005000)
def q11EdgeS004G004082F00LogArgument : Rat := ((880726397728994183091775912970158482227001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082F00AtanArgument : Rat := ((305607577564005472583 : Rat) / 66801924912500000000)
theorem q11EdgeS004G004082F00U_exact : q11EdgeS004G004082X + frequencyEdge 0 = q11EdgeS004G004082F00U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 2 + (1 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (916822732692016417749 : Int) * 337007526277920005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G004082X + frequencyEdge 0) = N3.frac (916822732692016417749) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082F00U = N3.frac (916822732692016417749) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (916822732692016417749 : Int) * 337007526277920005000 = (916822732692016417749 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X + frequencyEdge 0) = q11EdgeS004G004082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082F00LogArgument_exact : q11EdgeS004G004082F00U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082F00LogArgument := by
  have hBridge1 : q11EdgeS004G004082F00U = N3.frac (916822732692016417749) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916822732692016417749 : Int) * (916822732692016417749 : Int) * (113574072767962942699154789179200025000000 : Int) = (840563923180856589897869662970158482227001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082F00U * q11EdgeS004G004082F00U) = N3.frac (840563923180856589897869662970158482227001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00U ^ 2) = (q11EdgeS004G004082F00U * q11EdgeS004G004082F00U) := pow_two q11EdgeS004G004082F00U
  have hBridge8 : (q11EdgeS004G004082F00U ^ 2) = N3.frac (840563923180856589897869662970158482227001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((840563923180856589897869662970158482227001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (880726397728994183091775912970158482227001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082F00U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (880726397728994183091775912970158482227001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082F00LogArgument = N3.frac (880726397728994183091775912970158482227001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (880726397728994183091775912970158482227001 : Int) * 113574072767962942699154789179200025000000 = (880726397728994183091775912970158482227001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082F00U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082F00AtanArgument_exact : q11EdgeS004G004082F00U / q11EdgeS004G004082Y = q11EdgeS004G004082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G004082F00U = N3.frac (916822732692016417749) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (916822732692016417749 : Int) * 67401505255584001 * (66801924912500000000 : Int) = (305607577564005472583 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082F00U / q11EdgeS004G004082Y) = N3.frac (305607577564005472583) (66801924912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082F00AtanArgument = N3.frac (305607577564005472583) (66801924912500000000) := rfl
  have hInt10 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305607577564005472583 : Int) * 66801924912500000000 = (305607577564005472583 : Int) * 66801924912500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082F00U / q11EdgeS004G004082Y) = q11EdgeS004G004082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082F00LogK : Int := 3
def q11EdgeS004G004082F00LogDown : Rat := ((33305938431 : Rat) / 34359738368)
def q11EdgeS004G004082F00LogUp : Rat := ((1065790029793 : Rat) / 1099511627776)
def q11EdgeS004G004082F00LogY : Rat := ((-1053799937 : Rat) / 67665676799)
theorem q11EdgeS004G004082F00LogK_exact : logRed q11EdgeS004G004082F00LogArgument = q11EdgeS004G004082F00LogK := by
  have hBridge1 : q11EdgeS004G004082F00LogArgument = N3.frac (880726397728994183091775912970158482227001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-44647456103411511519637083736896853226999 : Int) * 880726397728994183091775912970158482227001 + (346225086618651653013875208602282180425396 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082F00LogArgument.num = (880726397728994183091775912970158482227001 : Int) ∧ q11EdgeS004G004082F00LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (-44647456103411511519637083736896853226999) (346225086618651653013875208602282180425396) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 880726397728994183091775912970158482227001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (880726397728994183091775912970158482227001 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 880726397728994183091775912970158482227001 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (908592582143703541593238313433600200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (880726397728994183091775912970158482227001 : Int) * 1 * (908592582143703541593238313433600200000000 : Int) = (880726397728994183091775912970158482227001 : Int) * 113574072767962942699154789179200025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082F00LogArgument / pow2z (3 : Int)) = N3.frac (880726397728994183091775912970158482227001) (908592582143703541593238313433600200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (908592582143703541593238313433600200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908592582143703541593238313433600199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (880726397728994183091775912970158482227001 : Int) * 3 ≤ (4 : Int) * 908592582143703541593238313433600200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 992191135387831617097625514823925353318997 rfl
  have hBridge42 : (q11EdgeS004G004082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (908592582143703541593238313433600200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908592582143703541593238313433600199999999 rfl
  have hInt45 : (2 : Int) * 908592582143703541593238313433600200000000 ≤ (880726397728994183091775912970158482227001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 824994028899575466088851112043275046681003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G004082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 880726397728994183091775912970158482227001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G004082F00LogDown_exact : rdn (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK) = q11EdgeS004G004082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogArgument = N3.frac (880726397728994183091775912970158482227001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908592582143703541593238313433600200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880726397728994183091775912970158482227001 : Int) * 1 * (908592582143703541593238313433600200000000 : Int) = (880726397728994183091775912970158482227001 : Int) * 113574072767962942699154789179200025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK) = N3.frac (880726397728994183091775912970158482227001) (908592582143703541593238313433600200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (908592582143703541593238313433600200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1065790029792 : Int) * 908592582143703541593238313433600200000000 ≤ (880726397728994183091775912970158482227001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571179142600537248294872734286276648779776 rfl
  have hInt18 : (880726397728994183091775912970158482227001 : Int) * 1099511627776 < ((1065790029792 : Int)+1) * 908592582143703541593238313433600200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337413439543166293298365579147323551220223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK)) = N3.frac (1065790029792) 1099511627776 := root129_rdn_cert (1065790029792 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F00LogDown = N3.frac (33305938431) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1065790029792 : Int) * 34359738368 = (33305938431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK)) = q11EdgeS004G004082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F00LogUp_exact : rup (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK) = q11EdgeS004G004082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogArgument = N3.frac (880726397728994183091775912970158482227001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908592582143703541593238313433600200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880726397728994183091775912970158482227001 : Int) * 1 * (908592582143703541593238313433600200000000 : Int) = (880726397728994183091775912970158482227001 : Int) * 113574072767962942699154789179200025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK) = N3.frac (880726397728994183091775912970158482227001) (908592582143703541593238313433600200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (908592582143703541593238313433600200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1065790029793 : Int)-1) * 908592582143703541593238313433600200000000 < (880726397728994183091775912970158482227001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571179142600537248294872734286276648779775 rfl
  have hInt18 : (880726397728994183091775912970158482227001 : Int) * 1099511627776 ≤ (1065790029793 : Int) * 908592582143703541593238313433600200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337413439543166293298365579147323551220224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK)) = N3.frac (1065790029793) 1099511627776 := root129_rup_cert (1065790029793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F00LogUp = N3.frac (1065790029793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1065790029793 : Int) * 1099511627776 = (1065790029793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082F00LogArgument / pow2z q11EdgeS004G004082F00LogK)) = q11EdgeS004G004082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F00LogY_exact : logCoordinate q11EdgeS004G004082F00LogDown = q11EdgeS004G004082F00LogY := by
  have hBridge1 : q11EdgeS004G004082F00LogDown = N3.frac (33305938431) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((33305938431 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-1053799937 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082F00LogDown - (1 : Rat)) = N3.frac (-1053799937) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((33305938431 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (67665676799 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082F00LogDown + (1 : Rat)) = N3.frac (67665676799) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1053799937 : Int) * 34359738368 * (67665676799 : Int) = (-1053799937 : Int) * 34359738368 * (67665676799 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082F00LogDown - (1 : Rat)) / (q11EdgeS004G004082F00LogDown + (1 : Rat))) = N3.frac (-1053799937) (67665676799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082F00LogDown = ((q11EdgeS004G004082F00LogDown - (1 : Rat)) / (q11EdgeS004G004082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082F00LogDown = N3.frac (-1053799937) (67665676799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt23 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1053799937 : Int) * 67665676799 = (-1053799937 : Int) * 67665676799 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082F00LogDown = q11EdgeS004G004082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082F00LogH0 : Rat := ((996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244 : Rat) / 996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495)
def q11EdgeS004G004082F00LogH1 : Rat := ((72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621 : Rat) / 217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495)
def q11EdgeS004G004082F00LogH2 : Rat := ((9504319345922787363123266139839229817722021504272844718624496657824 : Rat) / 47513363899495269448977711250687370784562386549906963197758571904495)
def q11EdgeS004G004082F00LogH3 : Rat := ((296546504205624353391141375079515000432264665 : Rat) / 2075433940790144720993420832314715223914547299)
def q11EdgeS004G004082F00LogH4 : Rat := ((50375076432098986586132 : Rat) / 453285737850005961753699)
def q11EdgeS004G004082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F00LogP1 : Rat := ((1110494307221203969 : Rat) / 4578643816666726886401)
def q11EdgeS004G004082F00LogP2 : Rat := ((1233197606370701745569540161901352961 : Rat) / 20963979199900451727206271033481971958732801)
def q11EdgeS004G004082F00LogP3 : Rat := ((1369458921553479425140435733834521208105574888443102209 : Rat) / 95986593736354079694904467173105799564772498080620127672239539201)
def q11EdgeS004G004082F00LogP4 : Rat := ((1520776336358428246490175852523505848385626849025853232863970602303467521 : Rat) / 439488423893858784159522589969573342114451833812479565580836647435511598830125713305601)
def q11EdgeS004G004082F00LogP5 : Rat := ((1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849 : Rat) / 2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001)
def q11EdgeS004G004082F00LogP6 : Rat := ((1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681 : Rat) / 9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401)
theorem q11EdgeS004G004082F00LogH6_exact : hsum (q11EdgeS004G004082F00LogY ^ 2) 6 0 = q11EdgeS004G004082F00LogH6 := by
  have hBridge1 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt2 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge6 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge8 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082F00LogH5_exact : hsum (q11EdgeS004G004082F00LogY ^ 2) 5 1 = q11EdgeS004G004082F00LogH5 := by
  have hBridge1 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt2 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge6 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge8 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1110494307221203969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4578643816666726886401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH6)) = q11EdgeS004G004082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 5 0 q11EdgeS004G004082F00LogH6 q11EdgeS004G004082F00LogH5 q11EdgeS004G004082F00LogH6_exact hBridge32
theorem q11EdgeS004G004082F00LogH4_exact : hsum (q11EdgeS004G004082F00LogY ^ 2) 4 2 = q11EdgeS004G004082F00LogH4 := by
  have hBridge1 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt2 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge6 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge8 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogH4 = N3.frac (50375076432098986586132) (453285737850005961753699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50365081983333995750411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1110494307221203969 : Int) * (1 : Int) * (50365081983333995750411 : Int) = (1110494307221203969 : Int) * 4578643816666726886401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH5) = N3.frac (1110494307221203969) (50365081983333995750411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50365081983333995750411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453285737850005961753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50365081983333995750411 + (1110494307221203969 : Int) * 9) * (453285737850005961753699 : Int) = (50375076432098986586132 : Int) * 9 * 50365081983333995750411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH5)) = N3.frac (50375076432098986586132) (453285737850005961753699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453285737850005961753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453285737850005961753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50375076432098986586132 : Int) * 453285737850005961753699 = (50375076432098986586132 : Int) * 453285737850005961753699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH5)) = q11EdgeS004G004082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 4 1 q11EdgeS004G004082F00LogH5 q11EdgeS004G004082F00LogH4 q11EdgeS004G004082F00LogH5_exact hBridge32
theorem q11EdgeS004G004082F00LogH3_exact : hsum (q11EdgeS004G004082F00LogY ^ 2) 3 3 = q11EdgeS004G004082F00LogH3 := by
  have hBridge1 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt2 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge6 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge8 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogH3 = N3.frac (296546504205624353391141375079515000432264665) (2075433940790144720993420832314715223914547299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F00LogH4 = N3.frac (50375076432098986586132) (453285737850005961753699) := rfl
  have hInt19 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453285737850005961753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2075433940790144720993420832314715223914547299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1110494307221203969 : Int) * (50375076432098986586132 : Int) * (2075433940790144720993420832314715223914547299 : Int) = (55941235603678963509827605984254158757908 : Int) * 4578643816666726886401 * 453285737850005961753699 := rfl
  have hBridge23 : ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH4) = N3.frac (55941235603678963509827605984254158757908) (2075433940790144720993420832314715223914547299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2075433940790144720993420832314715223914547299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2075433940790144720993420832314715223914547299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2075433940790144720993420832314715223914547299 + (55941235603678963509827605984254158757908 : Int) * 7) * (2075433940790144720993420832314715223914547299 : Int) = (296546504205624353391141375079515000432264665 : Int) * 7 * 2075433940790144720993420832314715223914547299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH4)) = N3.frac (296546504205624353391141375079515000432264665) (2075433940790144720993420832314715223914547299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2075433940790144720993420832314715223914547299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2075433940790144720993420832314715223914547299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296546504205624353391141375079515000432264665 : Int) * 2075433940790144720993420832314715223914547299 = (296546504205624353391141375079515000432264665 : Int) * 2075433940790144720993420832314715223914547299 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH4)) = q11EdgeS004G004082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 3 2 q11EdgeS004G004082F00LogH4 q11EdgeS004G004082F00LogH3 q11EdgeS004G004082F00LogH4_exact hBridge32
theorem q11EdgeS004G004082F00LogH2_exact : hsum (q11EdgeS004G004082F00LogY ^ 2) 2 4 = q11EdgeS004G004082F00LogH2 := by
  have hBridge1 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt2 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge6 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge8 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogH2 = N3.frac (9504319345922787363123266139839229817722021504272844718624496657824) (47513363899495269448977711250687370784562386549906963197758571904495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F00LogH3 = N3.frac (296546504205624353391141375079515000432264665) (2075433940790144720993420832314715223914547299) := rfl
  have hInt19 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2075433940790144720993420832314715223914547299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9502672779899053889795542250137474156912477309981392639551714380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1110494307221203969 : Int) * (296546504205624353391141375079515000432264665 : Int) * (9502672779899053889795542250137474156912477309981392639551714380899 : Int) = (329313204746694665544777940351132161908838858290415814556455385 : Int) * 4578643816666726886401 * 2075433940790144720993420832314715223914547299 := rfl
  have hBridge23 : ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH3) = N3.frac (329313204746694665544777940351132161908838858290415814556455385) (9502672779899053889795542250137474156912477309981392639551714380899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9502672779899053889795542250137474156912477309981392639551714380899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47513363899495269448977711250687370784562386549906963197758571904495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9502672779899053889795542250137474156912477309981392639551714380899 + (329313204746694665544777940351132161908838858290415814556455385 : Int) * 5) * (47513363899495269448977711250687370784562386549906963197758571904495 : Int) = (9504319345922787363123266139839229817722021504272844718624496657824 : Int) * 5 * 9502672779899053889795542250137474156912477309981392639551714380899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH3)) = N3.frac (9504319345922787363123266139839229817722021504272844718624496657824) (47513363899495269448977711250687370784562386549906963197758571904495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47513363899495269448977711250687370784562386549906963197758571904495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47513363899495269448977711250687370784562386549906963197758571904495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9504319345922787363123266139839229817722021504272844718624496657824 : Int) * 47513363899495269448977711250687370784562386549906963197758571904495 = (9504319345922787363123266139839229817722021504272844718624496657824 : Int) * 47513363899495269448977711250687370784562386549906963197758571904495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH3)) = q11EdgeS004G004082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 2 3 q11EdgeS004G004082F00LogH3 q11EdgeS004G004082F00LogH2 q11EdgeS004G004082F00LogH3_exact hBridge32
theorem q11EdgeS004G004082F00LogH1_exact : hsum (q11EdgeS004G004082F00LogY ^ 2) 1 5 = q11EdgeS004G004082F00LogH1 := by
  have hBridge1 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt2 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge6 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge8 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogH1 = N3.frac (72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621) (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F00LogH2 = N3.frac (9504319345922787363123266139839229817722021504272844718624496657824) (47513363899495269448977711250687370784562386549906963197758571904495) := rfl
  have hInt19 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47513363899495269448977711250687370784562386549906963197758571904495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1110494307221203969 : Int) * (9504319345922787363123266139839229817722021504272844718624496657824 : Int) * (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) = (10554492527659612190281533319803241314220699246609827930176024119934505889305903703456 : Int) * 4578643816666726886401 * 47513363899495269448977711250687370784562386549906963197758571904495 := rfl
  have hBridge23 : ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH2) = N3.frac (10554492527659612190281533319803241314220699246609827930176024119934505889305903703456) (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 + (10554492527659612190281533319803241314220699246609827930176024119934505889305903703456 : Int) * 3) * (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) = (72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621 : Int) * 3 * 217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH2)) = N3.frac (72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621) (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621 : Int) * 217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 = (72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621 : Int) * 217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH2)) = q11EdgeS004G004082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 1 4 q11EdgeS004G004082F00LogH2 q11EdgeS004G004082F00LogH1 q11EdgeS004G004082F00LogH2_exact hBridge32
theorem q11EdgeS004G004082F00LogH0_exact : hsum (q11EdgeS004G004082F00LogY ^ 2) 0 6 = q11EdgeS004G004082F00LogH0 := by
  have hBridge1 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt2 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge6 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge8 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F00LogH0 = N3.frac (996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244) (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F00LogH1 = N3.frac (72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621) (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495) := rfl
  have hInt19 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1110494307221203969 : Int) * (72526144435014358998511508878299404690198773278305738148768222850979348312860048599127621 : Int) * (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) = (80539870519786248136393690865793055606013402711751432867732201412502119031714266240912644778613566702727749 : Int) * 4578643816666726886401 * 217546769827460098158963682034938804346653657737177384962514140480578241420912228086272495 := rfl
  have hBridge23 : ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH1) = N3.frac (80539870519786248136393690865793055606013402711751432867732201412502119031714266240912644778613566702727749) (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 + (80539870519786248136393690865793055606013402711751432867732201412502119031714266240912644778613566702727749 : Int) * 1) * (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) = (996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244 : Int) * 1 * 996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH1)) = N3.frac (996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244) (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244 : Int) * 996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 = (996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244 : Int) * 996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F00LogY ^ 2) * q11EdgeS004G004082F00LogH1)) = q11EdgeS004G004082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 0 5 q11EdgeS004G004082F00LogH1 q11EdgeS004G004082F00LogH0 q11EdgeS004G004082F00LogH1_exact hBridge32
theorem q11EdgeS004G004082F00LogP0_exact : (q11EdgeS004G004082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F00LogP0 := by
  have hBridge1 : q11EdgeS004G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082F00LogP1_exact : (q11EdgeS004G004082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F00LogP1 := by
  have hBridge1 : q11EdgeS004G004082F00LogP1 = N3.frac (1110494307221203969) (4578643816666726886401) := rfl
  have hBridge2 : q11EdgeS004G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt4 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge8 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge10 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1110494307221203969 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 1 * 4578643816666726886401 := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogP0 * (q11EdgeS004G004082F00LogY ^ 2)) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1110494307221203969 : Int) * 4578643816666726886401 = (1110494307221203969 : Int) * 4578643816666726886401 := rfl
  have hBridge19 : (q11EdgeS004G004082F00LogP0 * (q11EdgeS004G004082F00LogY ^ 2)) = q11EdgeS004G004082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 0 q11EdgeS004G004082F00LogP0 q11EdgeS004G004082F00LogP1 q11EdgeS004G004082F00LogP0_exact hBridge19
theorem q11EdgeS004G004082F00LogP2_exact : (q11EdgeS004G004082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F00LogP2 := by
  have hBridge1 : q11EdgeS004G004082F00LogP2 = N3.frac (1233197606370701745569540161901352961) (20963979199900451727206271033481971958732801) := rfl
  have hBridge2 : q11EdgeS004G004082F00LogP1 = N3.frac (1110494307221203969) (4578643816666726886401) := rfl
  have hBridge3 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt4 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge8 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge10 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge9.trans hBridge8
  have hInt11 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20963979199900451727206271033481971958732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1110494307221203969 : Int) * (1110494307221203969 : Int) * (20963979199900451727206271033481971958732801 : Int) = (1233197606370701745569540161901352961 : Int) * 4578643816666726886401 * 4578643816666726886401 := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogP1 * (q11EdgeS004G004082F00LogY ^ 2)) = N3.frac (1233197606370701745569540161901352961) (20963979199900451727206271033481971958732801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20963979199900451727206271033481971958732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20963979199900451727206271033481971958732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1233197606370701745569540161901352961 : Int) * 20963979199900451727206271033481971958732801 = (1233197606370701745569540161901352961 : Int) * 20963979199900451727206271033481971958732801 := rfl
  have hBridge19 : (q11EdgeS004G004082F00LogP1 * (q11EdgeS004G004082F00LogY ^ 2)) = q11EdgeS004G004082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 1 q11EdgeS004G004082F00LogP1 q11EdgeS004G004082F00LogP2 q11EdgeS004G004082F00LogP1_exact hBridge19
theorem q11EdgeS004G004082F00LogP3_exact : (q11EdgeS004G004082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F00LogP3 := by
  have hBridge1 : q11EdgeS004G004082F00LogP3 = N3.frac (1369458921553479425140435733834521208105574888443102209) (95986593736354079694904467173105799564772498080620127672239539201) := rfl
  have hBridge2 : q11EdgeS004G004082F00LogP2 = N3.frac (1233197606370701745569540161901352961) (20963979199900451727206271033481971958732801) := rfl
  have hBridge3 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt4 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge8 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge10 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge9.trans hBridge8
  have hInt11 : (20963979199900451727206271033481971958732801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95986593736354079694904467173105799564772498080620127672239539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1233197606370701745569540161901352961 : Int) * (1110494307221203969 : Int) * (95986593736354079694904467173105799564772498080620127672239539201 : Int) = (1369458921553479425140435733834521208105574888443102209 : Int) * 20963979199900451727206271033481971958732801 * 4578643816666726886401 := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogP2 * (q11EdgeS004G004082F00LogY ^ 2)) = N3.frac (1369458921553479425140435733834521208105574888443102209) (95986593736354079694904467173105799564772498080620127672239539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95986593736354079694904467173105799564772498080620127672239539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95986593736354079694904467173105799564772498080620127672239539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1369458921553479425140435733834521208105574888443102209 : Int) * 95986593736354079694904467173105799564772498080620127672239539201 = (1369458921553479425140435733834521208105574888443102209 : Int) * 95986593736354079694904467173105799564772498080620127672239539201 := rfl
  have hBridge19 : (q11EdgeS004G004082F00LogP2 * (q11EdgeS004G004082F00LogY ^ 2)) = q11EdgeS004G004082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 2 q11EdgeS004G004082F00LogP2 q11EdgeS004G004082F00LogP3 q11EdgeS004G004082F00LogP2_exact hBridge19
theorem q11EdgeS004G004082F00LogP4_exact : (q11EdgeS004G004082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F00LogP4 := by
  have hBridge1 : q11EdgeS004G004082F00LogP4 = N3.frac (1520776336358428246490175852523505848385626849025853232863970602303467521) (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601) := rfl
  have hBridge2 : q11EdgeS004G004082F00LogP3 = N3.frac (1369458921553479425140435733834521208105574888443102209) (95986593736354079694904467173105799564772498080620127672239539201) := rfl
  have hBridge3 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt4 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge8 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge10 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge9.trans hBridge8
  have hInt11 : (95986593736354079694904467173105799564772498080620127672239539201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1369458921553479425140435733834521208105574888443102209 : Int) * (1110494307221203969 : Int) * (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 : Int) = (1520776336358428246490175852523505848385626849025853232863970602303467521 : Int) * 95986593736354079694904467173105799564772498080620127672239539201 * 4578643816666726886401 := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogP3 * (q11EdgeS004G004082F00LogY ^ 2)) = N3.frac (1520776336358428246490175852523505848385626849025853232863970602303467521) (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1520776336358428246490175852523505848385626849025853232863970602303467521 : Int) * 439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 = (1520776336358428246490175852523505848385626849025853232863970602303467521 : Int) * 439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 := rfl
  have hBridge19 : (q11EdgeS004G004082F00LogP3 * (q11EdgeS004G004082F00LogY ^ 2)) = q11EdgeS004G004082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 3 q11EdgeS004G004082F00LogP3 q11EdgeS004G004082F00LogP4 q11EdgeS004G004082F00LogP3_exact hBridge19
theorem q11EdgeS004G004082F00LogP5_exact : (q11EdgeS004G004082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F00LogP5 := by
  have hBridge1 : q11EdgeS004G004082F00LogP5 = N3.frac (1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849) (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001) := rfl
  have hBridge2 : q11EdgeS004G004082F00LogP4 = N3.frac (1520776336358428246490175852523505848385626849025853232863970602303467521) (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601) := rfl
  have hBridge3 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt4 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge8 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge10 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge9.trans hBridge8
  have hInt11 : (439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1520776336358428246490175852523505848385626849025853232863970602303467521 : Int) * (1110494307221203969 : Int) * (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 : Int) = (1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849 : Int) * 439488423893858784159522589969573342114451833812479565580836647435511598830125713305601 * 4578643816666726886401 := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogP4 * (q11EdgeS004G004082F00LogY ^ 2)) = N3.frac (1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849) (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849 : Int) * 2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 = (1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849 : Int) * 2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 := rfl
  have hBridge19 : (q11EdgeS004G004082F00LogP4 * (q11EdgeS004G004082F00LogY ^ 2)) = q11EdgeS004G004082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 4 q11EdgeS004G004082F00LogP4 q11EdgeS004G004082F00LogP5 q11EdgeS004G004082F00LogP4_exact hBridge19
theorem q11EdgeS004G004082F00LogP6_exact : (q11EdgeS004G004082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F00LogP6 := by
  have hBridge1 : q11EdgeS004G004082F00LogP6 = N3.frac (1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681) (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401) := rfl
  have hBridge2 : q11EdgeS004G004082F00LogP5 = N3.frac (1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849) (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001) := rfl
  have hBridge3 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hInt4 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge8 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge10 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge9.trans hBridge8
  have hInt11 : (2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1688813464082753440759096350381562046399601915927171412470467177994353302758750505107790849 : Int) * (1110494307221203969 : Int) * (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 : Int) = (1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681 : Int) * 2012260954558221910941312183744352607135824280829749303515743357943925745797101961455810047765068532124032001 * 4578643816666726886401 := rfl
  have hBridge15 : (q11EdgeS004G004082F00LogP5 * (q11EdgeS004G004082F00LogY ^ 2)) = N3.frac (1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681) (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681 : Int) * 9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 = (1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681 : Int) * 9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 := rfl
  have hBridge19 : (q11EdgeS004G004082F00LogP5 * (q11EdgeS004G004082F00LogY ^ 2)) = q11EdgeS004G004082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00LogY ^ 2) 5 q11EdgeS004G004082F00LogP5 q11EdgeS004G004082F00LogP6 q11EdgeS004G004082F00LogP5_exact hBridge19
def q11EdgeS004G004082F00LogPositive : QI := ⟨((1126060309853 : Rat) / 549755813888), ((563030154927 : Rat) / 274877906944)⟩
theorem q11EdgeS004G004082F00LogPositive_exact : logPos q11EdgeS004G004082F00LogArgument q11EdgeS004G004082F00LogK = q11EdgeS004G004082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082F00LogArgument q11EdgeS004G004082F00LogK q11EdgeS004G004082F00LogDown q11EdgeS004G004082F00LogUp q11EdgeS004G004082F00LogY q11EdgeS004G004082F00LogH0 q11EdgeS004G004082F00LogP6 q11EdgeS004G004082F00LogPositive
    q11EdgeS004G004082F00LogDown_exact q11EdgeS004G004082F00LogUp_exact q11EdgeS004G004082F00LogY_exact q11EdgeS004G004082F00LogH0_exact q11EdgeS004G004082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F00LogDown = N3.frac (33305938431) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G004082F00LogUp = N3.frac (1065790029793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082F00LogY = N3.frac (-1053799937) (67665676799) := rfl
  have hBridge7 : q11EdgeS004G004082F00LogH0 = N3.frac (996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244) (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495) := rfl
  have hBridge8 : q11EdgeS004G004082F00LogP6 = N3.frac (1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681) (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (33305938431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33305938430 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (67665676799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67665676798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1053799937 : Int) * 1 < (0 : Int) * 67665676799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1053799936 rfl
  have hBridge16 : q11EdgeS004G004082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082F00LogY) = N3.frac (1053799937) (67665676799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1053799937) (67665676799))
  have hInt18 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1053799937 : Int) * (996149712376839632164085924644320333587839032413437656673160694383655746288597185186866886288487536968098568244 : Int) * (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 : Int) = (-1049742504145281724633616921052771514942683756323421560555604369332372679268611697568297657998194330282267442225317400628 : Int) * 67665676799 * 996069172506319845915949530953454540532233019010725905240292962182243244169565470920625973643708923401395840495 := rfl
  have hBridge22 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0) = N3.frac (-1049742504145281724633616921052771514942683756323421560555604369332372679268611697568297657998194330282267442225317400628) (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1049742504145281724633616921052771514942683756323421560555604369332372679268611697568297657998194330282267442225317400628 : Int) * (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 : Int) = (-2099485008290563449267233842105543029885367512646843121111208738664745358537223395136595315996388660564534884450634801256 : Int) * 1 * 67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) = N3.frac (-2099485008290563449267233842105543029885367512646843121111208738664745358537223395136595315996388660564534884450634801256) (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (623432717911628498562996981903140582628174997444895403824790133997276400212435160644160183166223167747386280937705961355767036628109063078399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1053799937 : Int) * (1875417737822418914003382261107520415851843963786770583984697238174888455916820240514070420371794751620679681 : Int) * (623432717911628498562996981903140582628174997444895403824790133997276400212435160644160183166223167747386280937705961355767036628109063078399 : Int) = (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097 : Int) * 67665676799 * 9213426177107888245346049212183253176895117535006913894634939170399479982484038948187158635120757801723591697518195119172815718401 := rfl
  have hBridge32 : ((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) = N3.frac (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097) (623432717911628498562996981903140582628174997444895403824790133997276400212435160644160183166223167747386280937705961355767036628109063078399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (67665676799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1053799937 : Int) * (-1053799937 : Int) * (4578643816666726886401 : Int) = (1110494307221203969 : Int) * 67665676799 * 67665676799 := rfl
  have hBridge37 : (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) = N3.frac (1110494307221203969) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082F00LogY ^ 2) = (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogY) := pow_two q11EdgeS004G004082F00LogY
  have hBridge39 : (q11EdgeS004G004082F00LogY ^ 2) = N3.frac (1110494307221203969) (4578643816666726886401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4578643816666726886401 - (1110494307221203969 : Int) * 1) * (4578643816666726886401 : Int) = (4577533322359505682432 : Int) * 1 * 4578643816666726886401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2)) = N3.frac (4577533322359505682432) (4578643816666726886401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (623432717911628498562996981903140582628174997444895403824790133997276400212435160644160183166223167747386280937705961355767036628109063078399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4578643816666726886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (623281511896944369428942448987418606690241159670073709468281192407195927340006056526628933827609764179391899754545907950133427063441921671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4577533322359505682432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097 : Int) * 4578643816666726886401 * (623281511896944369428942448987418606690241159670073709468281192407195927340006056526628933827609764179391899754545907950133427063441921671168 : Int) = (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097 : Int) * 623432717911628498562996981903140582628174997444895403824790133997276400212435160644160183166223167747386280937705961355767036628109063078399 * (4577533322359505682432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))) = N3.frac (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097) (623281511896944369428942448987418606690241159670073709468281192407195927340006056526628933827609764179391899754545907950133427063441921671168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (623281511896944369428942448987418606690241159670073709468281192407195927340006056526628933827609764179391899754545907950133427063441921671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097 : Int) * (311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 : Int) = (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097 : Int) * 1 * 623281511896944369428942448987418606690241159670073709468281192407195927340006056526628933827609764179391899754545907950133427063441921671168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2)))) = N3.frac (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097) (311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G004082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G004082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G004082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1065790029793 : Int) * 34359738368 - (33305938431 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS004G004082F00LogUp - q11EdgeS004G004082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1065790029792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (33305938431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1065790029792 : Int) = (1 : Int) * 1099511627776 * (33305938431 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082F00LogUp - q11EdgeS004G004082F00LogDown) / q11EdgeS004G004082F00LogDown) = N3.frac (1) (1065790029792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2099485008290563449267233842105543029885367512646843121111208738664745358537223395136595315996388660564534884450634801256 : Int) * 311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 - (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097 : Int) * 67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505) * (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) = (-1601743764207379539639871356253641476840211156834026237616178628983610032489776109177189009713489219175604878033665889005143272823320766838437 : Int) * 67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 * 311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) = N3.frac (-1601743764207379539639871356253641476840211156834026237616178628983610032489776109177189009713489219175604878033665889005143272823320766838437) (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1601743764207379539639871356253641476840211156834026237616178628983610032489776109177189009713489219175604878033665889005143272823320766838437 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360) * (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 : Int) = (10044541105819044379420863807799509764047924097707038289071635031773794031313224746723787107941695988378984801502820568950778843813265250802864581946304584811 : Int) * 51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) + ((q11EdgeS004G004082F00LogK : Rat) * L2.lo)) = N3.frac (10044541105819044379420863807799509764047924097707038289071635031773794031313224746723787107941695988378984801502820568950778843813265250802864581946304584811) (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2099485008290563449267233842105543029885367512646843121111208738664745358537223395136595315996388660564534884450634801256 : Int) * 311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 + (1976315093965947568764372644542022564450886970372329122836527158552771449827172446694052256601360825834802895734980097 : Int) * 67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505) * (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) = (-1601743764207379539639219172272632714142518913861327370169909836283387163879240055214866595135046252268195840788987439932617787867728223406427 : Int) * 67399694696260015478668121080692101252193124906135801818366364011098001096779058307585310115339900390511098688397626175505 * 311640755948472184714471224493709303345120579835036854734140596203597963670003028263314466913804882089695949877272953975066713531720960835584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) = N3.frac (-1601743764207379539639219172272632714142518913861327370169909836283387163879240055214866595135046252268195840788987439932617787867728223406427) (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1065790029792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1601743764207379539639219172272632714142518913861327370169909836283387163879240055214866595135046252268195840788987439932617787867728223406427 : Int) * 1065790029792 + (1 : Int) * 51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360) * (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) = (-1601743764159132958892415602273743819862628788540712350211927113192617019616890505921260230740253582988962030772130307000668404689756968192347 : Int) * 51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 * 1065790029792 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) + ((q11EdgeS004G004082F00LogUp - q11EdgeS004G004082F00LogDown) / q11EdgeS004G004082F00LogDown)) = N3.frac (-1601743764159132958892415602273743819862628788540712350211927113192617019616890505921260230740253582988962030772130307000668404689756968192347) (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1601743764159132958892415602273743819862628788540712350211927113192617019616890505921260230740253582988962030772130307000668404689756968192347 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360) * (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 : Int) = (10044541105823645531926902275986307038485947247618699436433398623808070636534618827684700744243679548481159894999512177249926865828151526176680883597134078869 : Int) * 51420724731497910477887752041462035051944895672781081031133198373593664005550499663446887040777805544799831729750037405886007732733958537871360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) + ((q11EdgeS004G004082F00LogUp - q11EdgeS004G004082F00LogDown) / q11EdgeS004G004082F00LogDown)) + ((q11EdgeS004G004082F00LogK : Rat) * L2.hi)) = N3.frac (10044541105823645531926902275986307038485947247618699436433398623808070636534618827684700744243679548481159894999512177249926865828151526176680883597134078869) (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2252120619706 : Int) * 4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 ≤ (10044541105819044379420863807799509764047924097707038289071635031773794031313224746723787107941695988378984801502820568950778843813265250802864581946304584811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2807362392582475067378103212349185072396462023039745477968769201186410389034923164689450620969272716497233807322431197204046178146812563479096273434455310336 rfl
  have hInt115 : (10044541105819044379420863807799509764047924097707038289071635031773794031313224746723787107941695988378984801502820568950778843813265250802864581946304584811 : Int) * 1099511627776 < ((2252120619706 : Int)+1) * 4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096500058160047217881882906106895846101090435988601635748614982086300793135038732535632447952560850626163231113508344220324371315883372520903726565544689663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) + ((q11EdgeS004G004082F00LogK : Rat) * L2.lo))) = N3.frac (2252120619706) 1099511627776 := root129_rdn_cert (2252120619706 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2252120619708 : Int)-1) * 4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 < (10044541105823645531926902275986307038485947247618699436433398623808070636534618827684700744243679548481159894999512177249926865828151526176680883597134078869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2962520623399930607457179543364133340840328303879893383951642411524046024170643750013556817581505078086218680562124095337967568470661344786869265776555065343 rfl
  have hInt119 : (10044541105823645531926902275986307038485947247618699436433398623808070636534618827684700744243679548481159894999512177249926865828151526176680883597134078869 : Int) * 1099511627776 ≤ (2252120619708 : Int) * 4903862450742522285259986118456080918497552459028347113717384183272711182169961897225083068921833567123397038435939541424370549462695936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1941341827342591677802806575091947577657224155148453729765741771748665157999318147211526251340328489037178357873815446086402980992034591213130734223444934656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) + ((q11EdgeS004G004082F00LogUp - q11EdgeS004G004082F00LogDown) / q11EdgeS004G004082F00LogDown)) + ((q11EdgeS004G004082F00LogK : Rat) * L2.hi))) = N3.frac (2252120619708) 1099511627776 := root129_rup_cert (2252120619708 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082F00LogPositive.lo = N3.frac (1126060309853) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G004082F00LogPositive.hi = N3.frac (563030154927) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2252120619706 : Int) * 549755813888 = (1126060309853 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) + ((q11EdgeS004G004082F00LogK : Rat) * L2.lo))) = q11EdgeS004G004082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2252120619708 : Int) * 274877906944 = (563030154927 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082F00LogY * q11EdgeS004G004082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F00LogY) * q11EdgeS004G004082F00LogP6) / ((1 : Rat) - (q11EdgeS004G004082F00LogY ^ 2))))) + ((q11EdgeS004G004082F00LogUp - q11EdgeS004G004082F00LogDown) / q11EdgeS004G004082F00LogDown)) + ((q11EdgeS004G004082F00LogK : Rat) * L2.hi))) = q11EdgeS004G004082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082F00LogValue : QI := ⟨((1126060309853 : Rat) / 549755813888), ((563030154927 : Rat) / 274877906944)⟩
theorem q11EdgeS004G004082F00LogValue_exact : logI q11EdgeS004G004082F00LogArgument = q11EdgeS004G004082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082F00LogArgument q11EdgeS004G004082F00LogK q11EdgeS004G004082F00LogPositive q11EdgeS004G004082F00LogValue q11EdgeS004G004082F00LogK_exact q11EdgeS004G004082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F00LogArgument = N3.frac (880726397728994183091775912970158482227001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (880726397728994183091775912970158482227001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880726397728994183091775912970158482227000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F00LogPositive.lo = N3.frac (1126060309853) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G004082F00LogPositive.hi = N3.frac (563030154927) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G004082F00LogValue.lo = N3.frac (1126060309853) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G004082F00LogValue.hi = N3.frac (563030154927) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1126060309853 : Int) * 549755813888 = (1126060309853 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G004082F00LogPositive.lo = q11EdgeS004G004082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (563030154927 : Int) * 274877906944 = (563030154927 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G004082F00LogPositive.hi = q11EdgeS004G004082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082F00AtanMagnitude : Rat := ((305607577564005472583 : Rat) / 66801924912500000000)
def q11EdgeS004G004082F00AtanReduced : Rat := ((66801924912500000000 : Rat) / 305607577564005472583)
def q11EdgeS004G004082F00AtanRatio : Rat := ((-38399877914005472583 : Rat) / 1289232235168521890332)
def q11EdgeS004G004082F00AtanDown : Rat := ((-32749035527 : Rat) / 1099511627776)
def q11EdgeS004G004082F00AtanUp : Rat := ((-16374517763 : Rat) / 549755813888)
def q11EdgeS004G004082F00AtanIndex : Nat := 1
theorem q11EdgeS004G004082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082F00AtanArgument = q11EdgeS004G004082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082F00AtanArgument = N3.frac (305607577564005472583) (66801924912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (0 : Int) * 66801924912500000000 ≤ (305607577564005472583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305607577564005472583 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082F00AtanMagnitude = N3.frac (305607577564005472583) (66801924912500000000) := rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305607577564005472583 : Int) * 66801924912500000000 = (305607577564005472583 : Int) * 66801924912500000000 := rfl
  have hBridge11 : q11EdgeS004G004082F00AtanArgument = q11EdgeS004G004082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082F00AtanMagnitude = q11EdgeS004G004082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G004082F00AtanMagnitude = N3.frac (305607577564005472583) (66801924912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (1 : Int) * 66801924912500000000 < (305607577564005472583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238805652651505472582 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 66801924912500000000 * (305607577564005472583 : Int) = (66801924912500000000 : Int) * 1 * (305607577564005472583 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082F00AtanMagnitude) = N3.frac (66801924912500000000) (305607577564005472583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082F00AtanReduced = N3.frac (66801924912500000000) (305607577564005472583) := rfl
  have hInt14 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (66801924912500000000 : Int) * 305607577564005472583 = (66801924912500000000 : Int) * 305607577564005472583 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082F00AtanMagnitude) = q11EdgeS004G004082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082F00AtanIndex_exact : atIdx q11EdgeS004G004082F00AtanReduced = q11EdgeS004G004082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G004082F00AtanReduced = N3.frac (66801924912500000000) (305607577564005472583) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (305607577564005472583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305607577564005472582 rfl
  have hInt12 : (1 : Int) * 305607577564005472583 ≤ (66801924912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228807821735994527417 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (305607577564005472583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305607577564005472582 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (66801924912500000000 : Int) * 8 < (3 : Int) * 305607577564005472583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382407333392016417748 rfl
  have hBridge25 : q11EdgeS004G004082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082F00AtanIndex]
theorem q11EdgeS004G004082F00AtanRatio_exact : (q11EdgeS004G004082F00AtanReduced - (q11EdgeS004G004082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082F00AtanReduced * ((q11EdgeS004G004082F00AtanIndex : Rat) / 4)) = q11EdgeS004G004082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G004082F00AtanReduced = N3.frac (66801924912500000000) (305607577564005472583) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1222430310256021890332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((66801924912500000000 : Int) * 4 - (1 : Int) * 305607577564005472583) * (1222430310256021890332 : Int) = (-38399877914005472583 : Int) * 305607577564005472583 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082F00AtanReduced - ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-38399877914005472583) (1222430310256021890332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66801924912500000000 : Int) * (1 : Int) * (305607577564005472583 : Int) = (16700481228125000000 : Int) * 305607577564005472583 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082F00AtanReduced * ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (16700481228125000000) (305607577564005472583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 305607577564005472583 + (16700481228125000000 : Int) * 1) * (305607577564005472583 : Int) = (322308058792130472583 : Int) * 1 * 305607577564005472583 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082F00AtanReduced * ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (322308058792130472583) (305607577564005472583) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1222430310256021890332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (305607577564005472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1289232235168521890332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (322308058792130472583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-38399877914005472583 : Int) * 305607577564005472583 * (1289232235168521890332 : Int) = (-38399877914005472583 : Int) * 1222430310256021890332 * (322308058792130472583 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082F00AtanReduced - ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F00AtanReduced * ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-38399877914005472583) (1289232235168521890332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082F00AtanRatio = N3.frac (-38399877914005472583) (1289232235168521890332) := rfl
  have hInt35 : (1289232235168521890332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1289232235168521890332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-38399877914005472583 : Int) * 1289232235168521890332 = (-38399877914005472583 : Int) * 1289232235168521890332 := rfl
  have hBridge38 : ((q11EdgeS004G004082F00AtanReduced - ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F00AtanReduced * ((q11EdgeS004G004082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082F00AtanDown_exact : rdn q11EdgeS004G004082F00AtanRatio = q11EdgeS004G004082F00AtanDown := by
  have hBridge1 : q11EdgeS004G004082F00AtanRatio = N3.frac (-38399877914005472583) (1289232235168521890332) := rfl
  have hInt2 : 0 < (1289232235168521890332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-32749035527 : Int) * 1289232235168521890332 ≤ (-38399877914005472583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459713710653396559556 rfl
  have hInt4 : (-38399877914005472583 : Int) * 1099511627776 < ((-32749035527 : Int)+1) * 1289232235168521890332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 829518524515125330775 rfl
  have hBridge5 : (rdn q11EdgeS004G004082F00AtanRatio) = N3.frac (-32749035527) 1099511627776 := root129_rdn_cert (-32749035527 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32749035527 : Int) * 1099511627776 = (-32749035527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082F00AtanRatio) = q11EdgeS004G004082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082F00AtanUp_exact : rup q11EdgeS004G004082F00AtanRatio = q11EdgeS004G004082F00AtanUp := by
  have hBridge1 : q11EdgeS004G004082F00AtanRatio = N3.frac (-38399877914005472583) (1289232235168521890332) := rfl
  have hInt2 : 0 < (1289232235168521890332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-32749035526 : Int)-1) * 1289232235168521890332 < (-38399877914005472583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459713710653396559555 rfl
  have hInt4 : (-38399877914005472583 : Int) * 1099511627776 ≤ (-32749035526 : Int) * 1289232235168521890332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 829518524515125330776 rfl
  have hBridge5 : (rup q11EdgeS004G004082F00AtanRatio) = N3.frac (-32749035526) 1099511627776 := root129_rup_cert (-32749035526 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F00AtanUp = N3.frac (-16374517763) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32749035526 : Int) * 549755813888 = (-16374517763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082F00AtanRatio) = q11EdgeS004G004082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082F00AtanH0 : Rat := ((8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G004082F00AtanH1 : Rat := ((2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G004082F00AtanH2 : Rat := ((1223649658409027649275574006913962947954253322162345285532122811630645003413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G004082F00AtanH3 : Rat := ((144588898507873428393184695998203610347873018891999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G004082F00AtanH4 : Rat := ((13288531521809382548258375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F00AtanP1 : Rat := ((1072499327948708167729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082F00AtanP2 : Rat := ((1150254808450430672717558424281716397017441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082F00AtanP3 : Rat := ((1233647509032856941096218620360137016032885825691838971566361489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082F00AtanP4 : Rat := ((1323086124363336958130979798026688695335336100514285214497654657294456440360458188481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082F00AtanP5 : Rat := ((1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082F00AtanP6 : Rat := ((1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082F00AtanH6_exact : hsum (-q11EdgeS004G004082F00AtanDown ^ 2) 6 0 = q11EdgeS004G004082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge8 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (-1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082F00AtanH5_exact : hsum (-q11EdgeS004G004082F00AtanDown ^ 2) 5 1 = q11EdgeS004G004082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge8 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (-1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1072499327948708167729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH6)) = q11EdgeS004G004082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F00AtanDown ^ 2) 5 0 q11EdgeS004G004082F00AtanH6 q11EdgeS004G004082F00AtanH5 q11EdgeS004G004082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3edbaea0b3179b60 : q11EdgeS004G004082F00AtanH4 = N3.frac (13288531521809382548258375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanH4_exact : hsum (-q11EdgeS004G004082F00AtanDown ^ 2) 4 2 = q11EdgeS004G004082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge8 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (-1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F00AtanH4 = N3.frac (13288531521809382548258375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3edbaea0b3179b60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1072499327948708167729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1072499327948708167729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH5) = N3.frac (-1072499327948708167729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1072499327948708167729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288531521809382548258375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH5)) = N3.frac (13288531521809382548258375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288531521809382548258375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288531521809382548258375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH5)) = q11EdgeS004G004082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F00AtanDown ^ 2) 4 1 q11EdgeS004G004082F00AtanH5 q11EdgeS004G004082F00AtanH4 q11EdgeS004G004082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_01dc62f463d58adf : q11EdgeS004G004082F00AtanH3 = N3.frac (144588898507873428393184695998203610347873018891999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanH3_exact : hsum (-q11EdgeS004G004082F00AtanDown ^ 2) 3 3 = q11EdgeS004G004082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge8 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (-1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F00AtanH3 = N3.frac (144588898507873428393184695998203610347873018891999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_01dc62f463d58adf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F00AtanH4 = N3.frac (13288531521809382548258375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3edbaea0b3179b60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1072499327948708167729 : Int) * (13288531521809382548258375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14251941126565786997157491529772656866328980375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH4) = N3.frac (-14251941126565786997157491529772656866328980375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14251941126565786997157491529772656866328980375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144588898507873428393184695998203610347873018891999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH4)) = N3.frac (144588898507873428393184695998203610347873018891999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144588898507873428393184695998203610347873018891999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144588898507873428393184695998203610347873018891999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH4)) = q11EdgeS004G004082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F00AtanDown ^ 2) 3 2 q11EdgeS004G004082F00AtanH4 q11EdgeS004G004082F00AtanH3 q11EdgeS004G004082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2981a4f2654f54bd : q11EdgeS004G004082F00AtanH2 = N3.frac (1223649658409027649275574006913962947954253322162345285532122811630645003413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanH2_exact : hsum (-q11EdgeS004G004082F00AtanDown ^ 2) 2 4 = q11EdgeS004G004082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge8 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (-1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F00AtanH2 = N3.frac (1223649658409027649275574006913962947954253322162345285532122811630645003413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2981a4f2654f54bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F00AtanH3 = N3.frac (144588898507873428393184695998203610347873018891999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_01dc62f463d58adf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1072499327948708167729 : Int) * (144588898507873428393184695998203610347873018891999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-155071496478538225130232220175916702838603674491730489230057173028100271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH3) = N3.frac (-155071496478538225130232220175916702838603674491730489230057173028100271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-155071496478538225130232220175916702838603674491730489230057173028100271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223649658409027649275574006913962947954253322162345285532122811630645003413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH3)) = N3.frac (1223649658409027649275574006913962947954253322162345285532122811630645003413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223649658409027649275574006913962947954253322162345285532122811630645003413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223649658409027649275574006913962947954253322162345285532122811630645003413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH3)) = q11EdgeS004G004082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F00AtanDown ^ 2) 2 3 q11EdgeS004G004082F00AtanH3 q11EdgeS004G004082F00AtanH2 q11EdgeS004G004082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3885b7ac2319468f : q11EdgeS004G004082F00AtanH1 = N3.frac (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanH1_exact : hsum (-q11EdgeS004G004082F00AtanDown ^ 2) 1 5 = q11EdgeS004G004082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge8 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (-1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F00AtanH1 = N3.frac (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3885b7ac2319468f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F00AtanH2 = N3.frac (1223649658409027649275574006913962947954253322162345285532122811630645003413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2981a4f2654f54bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1072499327948708167729 : Int) * (1223649658409027649275574006913962947954253322162345285532122811630645003413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1312363436288348469943890518330648458877957280906504561655774296469836104130268234945396181459077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH2) = N3.frac (-1312363436288348469943890518330648458877957280906504561655774296469836104130268234945396181459077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1312363436288348469943890518330648458877957280906504561655774296469836104130268234945396181459077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH2)) = N3.frac (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH2)) = q11EdgeS004G004082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F00AtanDown ^ 2) 1 4 q11EdgeS004G004082F00AtanH2 q11EdgeS004G004082F00AtanH1 q11EdgeS004G004082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9318308372e839a : q11EdgeS004G004082F00AtanH0 = N3.frac (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanH0_exact : hsum (-q11EdgeS004G004082F00AtanDown ^ 2) 0 6 = q11EdgeS004G004082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge8 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (-1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F00AtanH0 = N3.frac (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9318308372e839a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F00AtanH1 = N3.frac (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3885b7ac2319468f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1072499327948708167729 : Int) * (2465752663052362796696306180107502043907245766041027444727177282738193947172509567041575814230286203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2644518074011396556253935626789155500333812866824967027586103491674124907734695023181821213408195453618141489107398542987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH1) = N3.frac (-2644518074011396556253935626789155500333812866824967027586103491674124907734695023181821213408195453618141489107398542987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2644518074011396556253935626789155500333812866824967027586103491674124907734695023181821213408195453618141489107398542987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH1)) = N3.frac (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F00AtanDown ^ 2)) * q11EdgeS004G004082F00AtanH1)) = q11EdgeS004G004082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F00AtanDown ^ 2) 0 5 q11EdgeS004G004082F00AtanH1 q11EdgeS004G004082F00AtanH0 q11EdgeS004G004082F00AtanH1_exact hBridge33
theorem q11EdgeS004G004082F00AtanP0_exact : (q11EdgeS004G004082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f8db22c54788242 : q11EdgeS004G004082F00AtanP1 = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanP1_exact : (q11EdgeS004G004082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G004082F00AtanP1 = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f8db22c54788242
  have hBridge2 : q11EdgeS004G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge10 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1072499327948708167729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00AtanP0 * (q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1072499327948708167729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1072499327948708167729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F00AtanP0 * (q11EdgeS004G004082F00AtanDown ^ 2)) = q11EdgeS004G004082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00AtanDown ^ 2) 0 q11EdgeS004G004082F00AtanP0 q11EdgeS004G004082F00AtanP1 q11EdgeS004G004082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e1930804c3e7d833 : q11EdgeS004G004082F00AtanP2 = N3.frac (1150254808450430672717558424281716397017441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanP2_exact : (q11EdgeS004G004082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G004082F00AtanP2 = N3.frac (1150254808450430672717558424281716397017441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e1930804c3e7d833
  have hBridge2 : q11EdgeS004G004082F00AtanP1 = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f8db22c54788242
  have hBridge3 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge10 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1072499327948708167729 : Int) * (1072499327948708167729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1150254808450430672717558424281716397017441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00AtanP1 * (q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (1150254808450430672717558424281716397017441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1150254808450430672717558424281716397017441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1150254808450430672717558424281716397017441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F00AtanP1 * (q11EdgeS004G004082F00AtanDown ^ 2)) = q11EdgeS004G004082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00AtanDown ^ 2) 1 q11EdgeS004G004082F00AtanP1 q11EdgeS004G004082F00AtanP2 q11EdgeS004G004082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37b20d97462a12c5 : q11EdgeS004G004082F00AtanP3 = N3.frac (1233647509032856941096218620360137016032885825691838971566361489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanP3_exact : (q11EdgeS004G004082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G004082F00AtanP3 = N3.frac (1233647509032856941096218620360137016032885825691838971566361489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37b20d97462a12c5
  have hBridge2 : q11EdgeS004G004082F00AtanP2 = N3.frac (1150254808450430672717558424281716397017441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e1930804c3e7d833
  have hBridge3 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge10 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1150254808450430672717558424281716397017441 : Int) * (1072499327948708167729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1233647509032856941096218620360137016032885825691838971566361489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00AtanP2 * (q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (1233647509032856941096218620360137016032885825691838971566361489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1233647509032856941096218620360137016032885825691838971566361489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1233647509032856941096218620360137016032885825691838971566361489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F00AtanP2 * (q11EdgeS004G004082F00AtanDown ^ 2)) = q11EdgeS004G004082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00AtanDown ^ 2) 2 q11EdgeS004G004082F00AtanP2 q11EdgeS004G004082F00AtanP3 q11EdgeS004G004082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c15ad9db2a64f241 : q11EdgeS004G004082F00AtanP4 = N3.frac (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanP4_exact : (q11EdgeS004G004082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G004082F00AtanP4 = N3.frac (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c15ad9db2a64f241
  have hBridge2 : q11EdgeS004G004082F00AtanP3 = N3.frac (1233647509032856941096218620360137016032885825691838971566361489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37b20d97462a12c5
  have hBridge3 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge10 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1233647509032856941096218620360137016032885825691838971566361489 : Int) * (1072499327948708167729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00AtanP3 * (q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F00AtanP3 * (q11EdgeS004G004082F00AtanDown ^ 2)) = q11EdgeS004G004082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00AtanDown ^ 2) 3 q11EdgeS004G004082F00AtanP3 q11EdgeS004G004082F00AtanP4 q11EdgeS004G004082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09f16c81fafcf466 : q11EdgeS004G004082F00AtanP5 = N3.frac (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanP5_exact : (q11EdgeS004G004082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G004082F00AtanP5 = N3.frac (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09f16c81fafcf466
  have hBridge2 : q11EdgeS004G004082F00AtanP4 = N3.frac (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c15ad9db2a64f241
  have hBridge3 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge10 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1323086124363336958130979798026688695335336100514285214497654657294456440360458188481 : Int) * (1072499327948708167729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00AtanP4 * (q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F00AtanP4 * (q11EdgeS004G004082F00AtanDown ^ 2)) = q11EdgeS004G004082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00AtanDown ^ 2) 4 q11EdgeS004G004082F00AtanP4 q11EdgeS004G004082F00AtanP5 q11EdgeS004G004082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_84a41a26be0c3876 : q11EdgeS004G004082F00AtanP6 = N3.frac (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanP6_exact : (q11EdgeS004G004082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G004082F00AtanP6 = N3.frac (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84a41a26be0c3876
  have hBridge2 : q11EdgeS004G004082F00AtanP5 = N3.frac (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09f16c81fafcf466
  have hBridge3 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32749035527 : Int) * (-32749035527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1072499327948708167729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F00AtanDown ^ 2) = (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanDown) := pow_two q11EdgeS004G004082F00AtanDown
  have hBridge10 : (q11EdgeS004G004082F00AtanDown ^ 2) = N3.frac (1072499327948708167729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1419008979197939803862108243446889786363070329113039467582080563462905870207034238520885504583724043729649 : Int) * (1072499327948708167729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F00AtanP5 * (q11EdgeS004G004082F00AtanDown ^ 2)) = N3.frac (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F00AtanP5 * (q11EdgeS004G004082F00AtanDown ^ 2)) = q11EdgeS004G004082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F00AtanDown ^ 2) 5 q11EdgeS004G004082F00AtanP5 q11EdgeS004G004082F00AtanP6 q11EdgeS004G004082F00AtanP5_exact hBridge19
def q11EdgeS004G004082F00AtanSeries : QI := ⟨((-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891 : Rat) / (3465 * 2 ^ 520)), ((-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G004082F00AtanShifted : QI := ⟨((244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973 : Rat) / (330448150634765625 * 2 ^ 520)), ((244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G004082F00AtanPositive : QI := ⟨((1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G004082F00AtanValue : QI := ⟨((372622823437 : Rat) / 274877906944), ((745245646875 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9c7338f59050cadf : q11EdgeS004G004082F00AtanSeries.lo = N3.frac (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_587213f684132c6a : q11EdgeS004G004082F00AtanSeries.hi = N3.frac (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanSeries_exact : atser q11EdgeS004G004082F00AtanRatio = q11EdgeS004G004082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082F00AtanRatio q11EdgeS004G004082F00AtanDown q11EdgeS004G004082F00AtanUp q11EdgeS004G004082F00AtanH0 q11EdgeS004G004082F00AtanP6 q11EdgeS004G004082F00AtanSeries
    q11EdgeS004G004082F00AtanDown_exact q11EdgeS004G004082F00AtanUp_exact q11EdgeS004G004082F00AtanH0_exact q11EdgeS004G004082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F00AtanDown = N3.frac (-32749035527) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082F00AtanUp = N3.frac (-16374517763) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G004082F00AtanH0 = N3.frac (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9318308372e839a
  have hBridge7 : q11EdgeS004G004082F00AtanP6 = N3.frac (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_84a41a26be0c3876
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32749035527 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32749035526 rfl
  have hBridge11 : q11EdgeS004G004082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-32749035527 : Int) * (8944851309497126866601505995363646989052096759286434504930648566921669885380620044368539327902269390471786349396462666004853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-292935253318453880258758909593867572528753696823713010771132466589269404102495943750313610730568122652485166447538390857122066051412531 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanH0) = N3.frac (-292935253318453880258758909593867572528753696823713010771132466589269404102495943750313610730568122652485166447538390857122066051412531) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G004082F00AtanDown) = N3.frac (32749035527) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32749035527) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32749035527 : Int) * (1521886176542972848074499239231599805529132186171716038589816400585604680537950902861720921424417490205987590848340974222297121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (49840304463656011843788149128330134212319840998416706670333600283185231287714839589600224424087423832036062160813458633815799611178817767 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G004082F00AtanDown) * q11EdgeS004G004082F00AtanP6) = N3.frac (49840304463656011843788149128330134212319840998416706670333600283185231287714839589600224424087423832036062160813458633815799611178817767) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (49840304463656011843788149128330134212319840998416706670333600283185231287714839589600224424087423832036062160813458633815799611178817767 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3833869574127385526445242240640779554793833922955131282333353867937325483670372276123094186468263371695081704677958356447369200859909059 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G004082F00AtanDown) * q11EdgeS004G004082F00AtanP6) / (13 : Rat)) = N3.frac (3833869574127385526445242240640779554793833922955131282333353867937325483670372276123094186468263371695081704677958356447369200859909059) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-292935253318453880258758909593867572528753696823713010771132466589269404102495943750313610730568122652485166447538390857122066051412531 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (3833869574127385526445242240640779554793833922955131282333353867937325483670372276123094186468263371695081704677958356447369200859909059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanH0) - (((-q11EdgeS004G004082F00AtanDown) * q11EdgeS004G004082F00AtanP6) / (13 : Rat))) = N3.frac (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-292935253318453880258758909593867572528753696823713010771132466589269404102495943750313610730568122652485166447538390857122066051412531 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (3833869574127385526445242240640779554793833922955131282333353867937325483670372276123094186468263371695081704677958356447369200859909059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-354136991212030877981729601457910303862161532928156651836356826217379731151627289423256184515471308454289647024726458601109347984525822617219912296722104602021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanH0) + (((-q11EdgeS004G004082F00AtanDown) * q11EdgeS004G004082F00AtanP6) / (13 : Rat))) = N3.frac (-354136991212030877981729601457910303862161532928156651836356826217379731151627289423256184515471308454289647024726458601109347984525822617219912296722104602021) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16374517763 : Int) * 1099511627776 - (-32749035527 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G004082F00AtanUp - q11EdgeS004G004082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-354136991212030877981729601457910303862161532928156651836356826217379731151627289423256184515471308454289647024726458601109347984525822617219912296722104602021 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanH0) + (((-q11EdgeS004G004082F00AtanDown) * q11EdgeS004G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F00AtanUp - q11EdgeS004G004082F00AtanDown)) = N3.frac (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G004082F00AtanSeries.lo = N3.frac (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c7338f59050cadf
  have hBridge53 : q11EdgeS004G004082F00AtanSeries.hi = N3.frac (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_587213f684132c6a
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanH0) - (((-q11EdgeS004G004082F00AtanDown) * q11EdgeS004G004082F00AtanP6) / (13 : Rat))) = q11EdgeS004G004082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G004082F00AtanDown * q11EdgeS004G004082F00AtanH0) + (((-q11EdgeS004G004082F00AtanDown) * q11EdgeS004G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F00AtanUp - q11EdgeS004G004082F00AtanDown)) = q11EdgeS004G004082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6e090fcfb09767db : q11EdgeS004G004082F00AtanShifted.lo = N3.frac (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ccffe951cd831f0 : q11EdgeS004G004082F00AtanShifted.hi = N3.frac (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanShifted_exact : atanS q11EdgeS004G004082F00AtanReduced = q11EdgeS004G004082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082F00AtanReduced q11EdgeS004G004082F00AtanRatio q11EdgeS004G004082F00AtanIndex q11EdgeS004G004082F00AtanSeries q11EdgeS004G004082F00AtanShifted
    q11EdgeS004G004082F00AtanIndex_exact q11EdgeS004G004082F00AtanRatio_exact q11EdgeS004G004082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082F00AtanSeries.lo = N3.frac (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c7338f59050cadf
  have hBridge9 : q11EdgeS004G004082F00AtanSeries.hi = N3.frac (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_587213f684132c6a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-354136991212030878008298317606613085560427061655797254151078095303458790938197431728061850117306988327822689736951523766956264197944074027400180858681274380891 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082F00AtanSeries.lo) = N3.frac (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-354136991201214019254884688376173069460928211678737759272022701179652752286525376348245696641754447807174647344657658284773674036193095381491178388135809142181 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082F00AtanSeries.hi) = N3.frac (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082F00AtanShifted.lo = N3.frac (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e090fcfb09767db
  have hBridge21 : q11EdgeS004G004082F00AtanShifted.hi = N3.frac (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ccffe951cd831f0
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082F00AtanSeries.lo) = q11EdgeS004G004082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082F00AtanSeries.hi) = q11EdgeS004G004082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_155cb837903e65f0 : q11EdgeS004G004082F00AtanPositive.lo = N3.frac (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_844dbaab08d136e3 : q11EdgeS004G004082F00AtanPositive.hi = N3.frac (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F00AtanPositive_exact : atanP q11EdgeS004G004082F00AtanMagnitude = q11EdgeS004G004082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082F00AtanMagnitude q11EdgeS004G004082F00AtanReduced q11EdgeS004G004082F00AtanShifted q11EdgeS004G004082F00AtanPositive
    q11EdgeS004G004082F00AtanReduced_exact q11EdgeS004G004082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F00AtanMagnitude = N3.frac (305607577564005472583) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (1 : Int) * 66801924912500000000 < (305607577564005472583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238805652651505472582 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082F00AtanShifted.lo = N3.frac (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e090fcfb09767db
  have hBridge24 : q11EdgeS004G004082F00AtanShifted.hi = N3.frac (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ccffe951cd831f0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (244088975962701603007062099329184343771548468677201781213312163429392711640234543892127259442499924388682427424660642181294939919681937640491105108988686376952128328239101291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F00AtanShifted.hi) = N3.frac (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (244088975961670026967061169198913139894870847193792231273499122940310128032062711686746432434631594506894868721506478294730787976406251393713796629778358903357408536061069973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F00AtanShifted.lo) = N3.frac (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082F00AtanPositive.lo = N3.frac (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_155cb837903e65f0
  have hBridge46 : q11EdgeS004G004082F00AtanPositive.hi = N3.frac (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_844dbaab08d136e3
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F00AtanShifted.hi) = q11EdgeS004G004082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F00AtanShifted.lo) = q11EdgeS004G004082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082F00AtanValue_exact : atanI q11EdgeS004G004082F00AtanArgument = q11EdgeS004G004082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082F00AtanArgument q11EdgeS004G004082F00AtanMagnitude q11EdgeS004G004082F00AtanPositive q11EdgeS004G004082F00AtanValue
    q11EdgeS004G004082F00AtanMagnitude_exact q11EdgeS004G004082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F00AtanArgument = N3.frac (305607577564005472583) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (0 : Int) * 66801924912500000000 ≤ (305607577564005472583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305607577564005472583 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F00AtanPositive.lo = N3.frac (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_155cb837903e65f0
  have hBridge10 : q11EdgeS004G004082F00AtanPositive.hi = N3.frac (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_844dbaab08d136e3
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1490491293748 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 854545183262731110540536999838082140508263438826646514195816848287876142784315866660430955873573911483701598553476283326485981994366559844782207147617958651765938243453845504 rfl
  have hInt13 : (1537555099303490468529320102814307845223023286240638723239594169391577838681665583231611659611337564187215789959789595850261153577220531236978415812443232403315942420387515029 : Int) * 1099511627776 < ((1490491293748 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279684662373282047419033230112680965734803030127275435360143610757434217669903866606622131117351878969080637496723281278207797398782728848196127662100825348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS004G004082F00AtanPositive.lo) = N3.frac (1490491293748) 1099511627776 := root129_rdn_cert (1490491293748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1490491293750 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 854545194778355247906372063247698565933589859053523747869299502632839609620716069606431005347618838301102410901492419859895565959558408061353187269008993508716702187957256191 rfl
  have hInt17 : (1537555099304522044574992182172759114889498758873802088710622542225430032037617217732219038421476992735338614097898388689089216700747215306779193188619306320375553886614140267 : Int) * 1099511627776 ≤ (1490491293750 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279684650857657910053198166703064540309476609900398201686660956412470750833503663660622081643306952151679825148707144744798213433590880631625147540709790491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS004G004082F00AtanPositive.hi) = N3.frac (1490491293750) 1099511627776 := root129_rup_cert (1490491293750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082F00AtanValue.lo = N3.frac (372622823437) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G004082F00AtanValue.hi = N3.frac (745245646875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1490491293748 : Int) * 274877906944 = (372622823437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082F00AtanPositive.lo) = q11EdgeS004G004082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1490491293750 : Int) * 549755813888 = (745245646875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082F00AtanPositive.hi) = q11EdgeS004G004082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082F00 : EV := ⟨⟨((958564638843 : Rat) / 1099511627776), ((7488786241 : Rat) / 8589934592)⟩, ⟨((1126060309853 : Rat) / 1099511627776), ((563030154927 : Rat) / 549755813888)⟩, ⟨((372622823437 : Rat) / 274877906944), ((745245646875 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G004082F00AtU_exact : edge q11EdgeS004G004082F00U q11EdgeS004G004082Y = q11EdgeS004G004082F00 := by
  refine q11Edge082_exact q11EdgeS004G004082F00U q11EdgeS004G004082Y q11EdgeS004G004082F00LogArgument q11EdgeS004G004082F00AtanArgument q11EdgeS004G004082F00LogValue q11EdgeS004G004082F00AtanValue q11EdgeS004G004082F00
    q11EdgeS004G004082F00LogArgument_exact q11EdgeS004G004082F00AtanArgument_exact q11EdgeS004G004082F00LogValue_exact q11EdgeS004G004082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F00U = N3.frac (916822732692016417749) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (916822732692016417749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916822732692016417749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082F00LogValue.lo = N3.frac (1126060309853) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G004082F00LogValue.hi = N3.frac (563030154927) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1126060309853 : Int) * (1099511627776 : Int) = (1126060309853 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.lo) = N3.frac (1126060309853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (563030154927 : Int) * (549755813888 : Int) = (563030154927 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.hi) = N3.frac (563030154927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082F00AtanValue.lo = N3.frac (372622823437) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G004082F00AtanValue.hi = N3.frac (745245646875) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1126060309853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (26548682077 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.lo) - (1 : Rat)) = N3.frac (26548682077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (916822732692016417749 : Int) * (26548682077 : Int) * (370543693790598919265064058880000 : Int) = (24340435251206698230882620984673 : Int) * 337007526277920005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.lo) - (1 : Rat))) = N3.frac (24340435251206698230882620984673) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (372622823437 : Int) * (578974521547810811351662592 : Int) = (466723535098541609517421875 : Int) * 67401505255584001 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.lo) = N3.frac (466723535098541609517421875) (578974521547810811351662592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((24340435251206698230882620984673 : Int) * 578974521547810811351662592 + (466723535098541609517421875 : Int) * 370543693790598919265064058880000) * (370543693790598919265064058880000 : Int) = (323043497714273328322032620984673 : Int) * 370543693790598919265064058880000 * 578974521547810811351662592 := rfl
  have hBridge57 : ((q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.lo)) = N3.frac (323043497714273328322032620984673) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((563030154927 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (13274341039 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.hi) - (1 : Rat)) = N3.frac (13274341039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (916822732692016417749 : Int) * (13274341039 : Int) * (185271846895299459632532029440000 : Int) = (12170217626061760481787318701211 : Int) * 337007526277920005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.hi) - (1 : Rat))) = N3.frac (12170217626061760481787318701211) (185271846895299459632532029440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (745245646875 : Int) * (1157949043095621622703325184 : Int) = (933447070198335755126953125 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.hi) = N3.frac (933447070198335755126953125) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12170217626061760481787318701211 : Int) * 1157949043095621622703325184 + (933447070198335755126953125 : Int) * 185271846895299459632532029440000) * (185271846895299459632532029440000 : Int) = (161521748857795481302099818701211 : Int) * 185271846895299459632532029440000 * 1157949043095621622703325184 := rfl
  have hBridge77 : ((q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.hi)) = N3.frac (161521748857795481302099818701211) (185271846895299459632532029440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (370543693790598919265064058880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (958564638843 : Int) * 370543693790598919265064058880000 ≤ (323043497714273328322032620984673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336567858357125236262579101237248 rfl
  have hInt80 : (323043497714273328322032620984673 : Int) * 1099511627776 < ((958564638843 : Int)+1) * 370543693790598919265064058880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33975835433473683002484957642751 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.lo))) = N3.frac (958564638843) 1099511627776 := root129_rdn_cert (958564638843 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185271846895299459632532029440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((958564638848 : Int)-1) * 185271846895299459632532029440000 < (161521748857795481302099818701211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151573648796823534689421136756735 rfl
  have hInt84 : (161521748857795481302099818701211 : Int) * 1099511627776 ≤ (958564638848 : Int) * 185271846895299459632532029440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33698198098475924943110892683264 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.hi))) = N3.frac (958564638848) 1099511627776 := root129_rup_cert (958564638848 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082F00.g.lo = N3.frac (958564638843) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (958564638843 : Int) * 1099511627776 = (958564638843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.lo))) = q11EdgeS004G004082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082F00.g.hi = N3.frac (7488786241) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (958564638848 : Int) * 8589934592 = (7488786241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F00AtanValue.hi))) = q11EdgeS004G004082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082F00.l.lo = N3.frac (1126060309853) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1126060309853 : Int) * 1099511627776 = (1126060309853 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.lo) = q11EdgeS004G004082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082F00.l.hi = N3.frac (563030154927) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (563030154927 : Int) * 549755813888 = (563030154927 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F00LogValue.hi) = q11EdgeS004G004082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082F00.a.lo = N3.frac (372622823437) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (372622823437 : Int) * 274877906944 = (372622823437 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G004082F00AtanValue.lo = q11EdgeS004G004082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082F00.a.hi = N3.frac (745245646875) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (745245646875 : Int) * 549755813888 = (745245646875 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G004082F00AtanValue.hi = q11EdgeS004G004082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082F00_exact : edge (q11EdgeS004G004082X + frequencyEdge 0) q11EdgeS004G004082Y = q11EdgeS004G004082F00 := by
  rw [q11EdgeS004G004082F00U_exact]
  exact q11EdgeS004G004082F00AtU_exact

end Li2Lean.P0.Q11Data
end
