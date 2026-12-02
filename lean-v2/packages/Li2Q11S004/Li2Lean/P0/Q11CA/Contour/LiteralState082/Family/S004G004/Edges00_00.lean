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
def q11EdgeS004G004082P00U : Rat := ((664067087983576413999 : Rat) / 337007526277920005000)
def q11EdgeS004G004082P00LogArgument : Rat := ((481147571891124611333772714001132243172001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082P00AtanArgument : Rat := ((221355695994525471333 : Rat) / 66801924912500000000)
theorem q11EdgeS004G004082P00U_exact : q11EdgeS004G004082X - pinnedEdge 0 = q11EdgeS004G004082P00U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (8 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (664067087983576413999 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 0) = N3.frac (664067087983576413999) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P00U = N3.frac (664067087983576413999) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (664067087983576413999 : Int) * 337007526277920005000 = (664067087983576413999 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 0) = q11EdgeS004G004082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P00LogArgument_exact : q11EdgeS004G004082P00U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P00LogArgument := by
  have hBridge1 : q11EdgeS004G004082P00U = N3.frac (664067087983576413999) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (664067087983576413999 : Int) * (664067087983576413999 : Int) * (113574072767962942699154789179200025000000 : Int) = (440985097342987018139866464001132243172001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082P00U * q11EdgeS004G004082P00U) = N3.frac (440985097342987018139866464001132243172001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00U ^ 2) = (q11EdgeS004G004082P00U * q11EdgeS004G004082P00U) := pow_two q11EdgeS004G004082P00U
  have hBridge8 : (q11EdgeS004G004082P00U ^ 2) = N3.frac (440985097342987018139866464001132243172001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((440985097342987018139866464001132243172001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (481147571891124611333772714001132243172001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P00U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (481147571891124611333772714001132243172001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P00LogArgument = N3.frac (481147571891124611333772714001132243172001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (481147571891124611333772714001132243172001 : Int) * 113574072767962942699154789179200025000000 = (481147571891124611333772714001132243172001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082P00U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P00AtanArgument_exact : q11EdgeS004G004082P00U / q11EdgeS004G004082Y = q11EdgeS004G004082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P00U = N3.frac (664067087983576413999) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (664067087983576413999 : Int) * 67401505255584001 * (66801924912500000000 : Int) = (221355695994525471333 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P00U / q11EdgeS004G004082Y) = N3.frac (221355695994525471333) (66801924912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P00AtanArgument = N3.frac (221355695994525471333) (66801924912500000000) := rfl
  have hInt10 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (221355695994525471333 : Int) * 66801924912500000000 = (221355695994525471333 : Int) * 66801924912500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P00U / q11EdgeS004G004082Y) = q11EdgeS004G004082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P00LogK : Int := 2
def q11EdgeS004G004082P00LogDown : Rat := ((145562312627 : Rat) / 137438953472)
def q11EdgeS004G004082P00LogUp : Rat := ((1164498501017 : Rat) / 1099511627776)
def q11EdgeS004G004082P00LogY : Rat := ((8123359155 : Rat) / 283001266099)
theorem q11EdgeS004G004082P00LogK_exact : logRed q11EdgeS004G004082P00LogArgument = q11EdgeS004G004082P00LogK := by
  have hBridge1 : q11EdgeS004G004082P00LogArgument = N3.frac (481147571891124611333772714001132243172001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9703977577531948494489841564031390828001 : Int) * 481147571891124611333772714001132243172001 + (-41110133108059695559486701047486798127602 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P00LogArgument.num = (481147571891124611333772714001132243172001 : Int) ∧ q11EdgeS004G004082P00LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (9703977577531948494489841564031390828001) (-41110133108059695559486701047486798127602) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 481147571891124611333772714001132243172001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (481147571891124611333772714001132243172001 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 481147571891124611333772714001132243172001 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (481147571891124611333772714001132243172001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (481147571891124611333772714001132243172001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P00LogArgument / pow2z (2 : Int)) = N3.frac (481147571891124611333772714001132243172001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (481147571891124611333772714001132243172001 : Int) * 3 ≤ (4 : Int) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373742448614033249185158484863803670483997 rfl
  have hBridge42 : (q11EdgeS004G004082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (454296291071851770796619156716800100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454296291071851770796619156716800099999999 rfl
  have hInt45 : (2 : Int) * 454296291071851770796619156716800100000000 ≤ (481147571891124611333772714001132243172001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534850133529670292408079828569796529516003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 481147571891124611333772714001132243172001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G004082P00LogDown_exact : rdn (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK) = q11EdgeS004G004082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogArgument = N3.frac (481147571891124611333772714001132243172001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (454296291071851770796619156716800100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481147571891124611333772714001132243172001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (481147571891124611333772714001132243172001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK) = N3.frac (481147571891124611333772714001132243172001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (454296291071851770796619156716800100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1164498501016 : Int) * 454296291071851770796619156716800100000000 ≤ (481147571891124611333772714001132243172001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180593010843563017254514122966179457099776 rfl
  have hInt18 : (481147571891124611333772714001132243172001 : Int) * 1099511627776 < ((1164498501016 : Int)+1) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273703280228288753542105033750620642900223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK)) = N3.frac (1164498501016) 1099511627776 := root129_rdn_cert (1164498501016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P00LogDown = N3.frac (145562312627) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1164498501016 : Int) * 137438953472 = (145562312627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK)) = q11EdgeS004G004082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P00LogUp_exact : rup (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK) = q11EdgeS004G004082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogArgument = N3.frac (481147571891124611333772714001132243172001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (454296291071851770796619156716800100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481147571891124611333772714001132243172001 : Int) * 1 * (454296291071851770796619156716800100000000 : Int) = (481147571891124611333772714001132243172001 : Int) * 113574072767962942699154789179200025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK) = N3.frac (481147571891124611333772714001132243172001) (454296291071851770796619156716800100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (454296291071851770796619156716800100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1164498501017 : Int)-1) * 454296291071851770796619156716800100000000 < (481147571891124611333772714001132243172001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180593010843563017254514122966179457099775 rfl
  have hInt18 : (481147571891124611333772714001132243172001 : Int) * 1099511627776 ≤ (1164498501017 : Int) * 454296291071851770796619156716800100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273703280228288753542105033750620642900224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK)) = N3.frac (1164498501017) 1099511627776 := root129_rup_cert (1164498501017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P00LogUp = N3.frac (1164498501017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1164498501017 : Int) * 1099511627776 = (1164498501017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P00LogArgument / pow2z q11EdgeS004G004082P00LogK)) = q11EdgeS004G004082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P00LogY_exact : logCoordinate q11EdgeS004G004082P00LogDown = q11EdgeS004G004082P00LogY := by
  have hBridge1 : q11EdgeS004G004082P00LogDown = N3.frac (145562312627) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((145562312627 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8123359155 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P00LogDown - (1 : Rat)) = N3.frac (8123359155) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((145562312627 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (283001266099 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P00LogDown + (1 : Rat)) = N3.frac (283001266099) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8123359155 : Int) * 137438953472 * (283001266099 : Int) = (8123359155 : Int) * 137438953472 * (283001266099 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P00LogDown - (1 : Rat)) / (q11EdgeS004G004082P00LogDown + (1 : Rat))) = N3.frac (8123359155) (283001266099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P00LogDown = ((q11EdgeS004G004082P00LogDown - (1 : Rat)) / (q11EdgeS004G004082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P00LogDown = N3.frac (8123359155) (283001266099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt23 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8123359155 : Int) * 283001266099 = (8123359155 : Int) * 283001266099 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P00LogDown = q11EdgeS004G004082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P00LogH0 : Rat := ((253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052 : Rat) / 253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077)
def q11EdgeS004G004082P00LogH1 : Rat := ((3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557 : Rat) / 9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431)
def q11EdgeS004G004082P00LogH2 : Rat := ((39580081016241387438749869983838986438730361700956404792687934477670752 : Rat) / 197783929220165325735010996062977027554085007088993758034161709063059385)
def q11EdgeS004G004082P00LogH3 : Rat := ((70603236692871080905258546767148005082639094311 : Rat) / 493905928458456634149317530821316358161017061277)
def q11EdgeS004G004082P00LogH4 : Rat := ((881580783425657174282036 : Rat) / 7928881944750063661102299)
def q11EdgeS004G004082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P00LogP1 : Rat := ((65988963961122314025 : Rat) / 80089716613637006677801)
def q11EdgeS004G004082P00LogP2 : Rat := ((4354543364662299561096314666770711700625 : Rat) / 6414362707252683560380747153523589067026195601)
def q11EdgeS004G004082P00LogP3 : Rat := ((287351805157844788398539714820521642322423405675843038765625 : Rat) / 513724491480948898013015574189550720919701317114269501387433010553401)
def q11EdgeS004G004082P00LogP4 : Rat := ((18962047914724460813942779902712918935076980613998155087899974257980279625390625 : Rat) / 41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201)
def q11EdgeS004G004082P00LogP5 : Rat := ((1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625 : Rat) / 3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001)
def q11EdgeS004G004082P00LogP6 : Rat := ((82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625 : Rat) / 263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801)
theorem q11EdgeS004G004082P00LogH6_exact : hsum (q11EdgeS004G004082P00LogY ^ 2) 6 0 = q11EdgeS004G004082P00LogH6 := by
  have hBridge1 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt2 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge6 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge8 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P00LogH5_exact : hsum (q11EdgeS004G004082P00LogY ^ 2) 5 1 = q11EdgeS004G004082P00LogH5 := by
  have hBridge1 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt2 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge6 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge8 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65988963961122314025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 80089716613637006677801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH6)) = q11EdgeS004G004082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 5 0 q11EdgeS004G004082P00LogH6 q11EdgeS004G004082P00LogH5 q11EdgeS004G004082P00LogH6_exact hBridge32
theorem q11EdgeS004G004082P00LogH4_exact : hsum (q11EdgeS004G004082P00LogY ^ 2) 4 2 = q11EdgeS004G004082P00LogH4 := by
  have hBridge1 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt2 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge6 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge8 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogH4 = N3.frac (881580783425657174282036) (7928881944750063661102299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (880986882750007073455811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65988963961122314025 : Int) * (1 : Int) * (880986882750007073455811 : Int) = (65988963961122314025 : Int) * 80089716613637006677801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH5) = N3.frac (65988963961122314025) (880986882750007073455811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (880986882750007073455811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7928881944750063661102299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 880986882750007073455811 + (65988963961122314025 : Int) * 9) * (7928881944750063661102299 : Int) = (881580783425657174282036 : Int) * 9 * 880986882750007073455811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH5)) = N3.frac (881580783425657174282036) (7928881944750063661102299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7928881944750063661102299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7928881944750063661102299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (881580783425657174282036 : Int) * 7928881944750063661102299 = (881580783425657174282036 : Int) * 7928881944750063661102299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH5)) = q11EdgeS004G004082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 4 1 q11EdgeS004G004082P00LogH5 q11EdgeS004G004082P00LogH4 q11EdgeS004G004082P00LogH5_exact hBridge32
theorem q11EdgeS004G004082P00LogH3_exact : hsum (q11EdgeS004G004082P00LogY ^ 2) 3 3 = q11EdgeS004G004082P00LogH3 := by
  have hBridge1 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt2 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge6 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge8 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogH3 = N3.frac (70603236692871080905258546767148005082639094311) (493905928458456634149317530821316358161017061277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P00LogH4 = N3.frac (881580783425657174282036) (7928881944750063661102299) := rfl
  have hInt19 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7928881944750063661102299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70557989779779519164188218688759479737288151611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65988963961122314025 : Int) * (881580783425657174282036 : Int) * (70557989779779519164188218688759479737288151611 : Int) = (6463844727365963010046868341217906478706100 : Int) * 80089716613637006677801 * 7928881944750063661102299 := rfl
  have hBridge23 : ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH4) = N3.frac (6463844727365963010046868341217906478706100) (70557989779779519164188218688759479737288151611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70557989779779519164188218688759479737288151611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493905928458456634149317530821316358161017061277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70557989779779519164188218688759479737288151611 + (6463844727365963010046868341217906478706100 : Int) * 7) * (493905928458456634149317530821316358161017061277 : Int) = (70603236692871080905258546767148005082639094311 : Int) * 7 * 70557989779779519164188218688759479737288151611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH4)) = N3.frac (70603236692871080905258546767148005082639094311) (493905928458456634149317530821316358161017061277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493905928458456634149317530821316358161017061277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493905928458456634149317530821316358161017061277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70603236692871080905258546767148005082639094311 : Int) * 493905928458456634149317530821316358161017061277 = (70603236692871080905258546767148005082639094311 : Int) * 493905928458456634149317530821316358161017061277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH4)) = q11EdgeS004G004082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 3 2 q11EdgeS004G004082P00LogH4 q11EdgeS004G004082P00LogH3 q11EdgeS004G004082P00LogH4_exact hBridge32
theorem q11EdgeS004G004082P00LogH2_exact : hsum (q11EdgeS004G004082P00LogY ^ 2) 2 4 = q11EdgeS004G004082P00LogH2 := by
  have hBridge1 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt2 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge6 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge8 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogH2 = N3.frac (39580081016241387438749869983838986438730361700956404792687934477670752) (197783929220165325735010996062977027554085007088993758034161709063059385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P00LogH3 = N3.frac (70603236692871080905258546767148005082639094311) (493905928458456634149317530821316358161017061277) := rfl
  have hInt19 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493905928458456634149317530821316358161017061277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39556785844033065147002199212595405510817001417798751606832341812611877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65988963961122314025 : Int) * (70603236692871080905258546767148005082639094311 : Int) * (39556785844033065147002199212595405510817001417798751606832341812611877 : Int) = (4659034441664458349534154248716185582672056631530637171118533011775 : Int) * 80089716613637006677801 * 493905928458456634149317530821316358161017061277 := rfl
  have hBridge23 : ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH3) = N3.frac (4659034441664458349534154248716185582672056631530637171118533011775) (39556785844033065147002199212595405510817001417798751606832341812611877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39556785844033065147002199212595405510817001417798751606832341812611877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197783929220165325735010996062977027554085007088993758034161709063059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39556785844033065147002199212595405510817001417798751606832341812611877 + (4659034441664458349534154248716185582672056631530637171118533011775 : Int) * 5) * (197783929220165325735010996062977027554085007088993758034161709063059385 : Int) = (39580081016241387438749869983838986438730361700956404792687934477670752 : Int) * 5 * 39556785844033065147002199212595405510817001417798751606832341812611877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH3)) = N3.frac (39580081016241387438749869983838986438730361700956404792687934477670752) (197783929220165325735010996062977027554085007088993758034161709063059385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197783929220165325735010996062977027554085007088993758034161709063059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197783929220165325735010996062977027554085007088993758034161709063059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39580081016241387438749869983838986438730361700956404792687934477670752 : Int) * 197783929220165325735010996062977027554085007088993758034161709063059385 = (39580081016241387438749869983838986438730361700956404792687934477670752 : Int) * 197783929220165325735010996062977027554085007088993758034161709063059385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH3)) = q11EdgeS004G004082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 2 3 q11EdgeS004G004082P00LogH3 q11EdgeS004G004082P00LogH2 q11EdgeS004G004082P00LogH3_exact hBridge32
theorem q11EdgeS004G004082P00LogH1_exact : hsum (q11EdgeS004G004082P00LogY ^ 2) 1 5 = q11EdgeS004G004082P00LogH1 := by
  have hBridge1 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt2 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge6 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge8 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogH1 = N3.frac (3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557) (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P00LogH2 = N3.frac (39580081016241387438749869983838986438730361700956404792687934477670752) (197783929220165325735010996062977027554085007088993758034161709063059385) := rfl
  have hInt19 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197783929220165325735010996062977027554085007088993758034161709063059385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3168091768394936141360166449993024640202008327033123175898801339926709458879265355250404842477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65988963961122314025 : Int) * (39580081016241387438749869983838986438730361700956404792687934477670752 : Int) * (3168091768394936141360166449993024640202008327033123175898801339926709458879265355250404842477 : Int) = (522369707951810874078245167945240893219619120852829676305232321757253512957333770860379360 : Int) * 80089716613637006677801 * 197783929220165325735010996062977027554085007088993758034161709063059385 := rfl
  have hBridge23 : ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH2) = N3.frac (522369707951810874078245167945240893219619120852829676305232321757253512957333770860379360) (3168091768394936141360166449993024640202008327033123175898801339926709458879265355250404842477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3168091768394936141360166449993024640202008327033123175898801339926709458879265355250404842477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3168091768394936141360166449993024640202008327033123175898801339926709458879265355250404842477 + (522369707951810874078245167945240893219619120852829676305232321757253512957333770860379360 : Int) * 3) * (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 : Int) = (3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557 : Int) * 3 * 3168091768394936141360166449993024640202008327033123175898801339926709458879265355250404842477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH2)) = N3.frac (3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557) (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557 : Int) * 9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 = (3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557 : Int) * 9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH2)) = q11EdgeS004G004082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 1 4 q11EdgeS004G004082P00LogH2 q11EdgeS004G004082P00LogH1 q11EdgeS004G004082P00LogH2_exact hBridge32
theorem q11EdgeS004G004082P00LogH0_exact : hsum (q11EdgeS004G004082P00LogY ^ 2) 0 6 = q11EdgeS004G004082P00LogH0 := by
  have hBridge1 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt2 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge6 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge8 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P00LogH0 = N3.frac (253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052) (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P00LogH1 = N3.frac (3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557) (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431) := rfl
  have hInt19 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65988963961122314025 : Int) * (3169658877518791573982401185496860362881667184395681664927717036891981219418137356562985980557 : Int) * (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) = (69720835145879648003660480829515289044336870184843332087659150078175555514305210375051376411869399562525832803975 : Int) * 80089716613637006677801 * 9504275305184808424080499349979073920606024981099369527696404019780128376637796065751214527431 := rfl
  have hBridge23 : ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH1) = N3.frac (69720835145879648003660480829515289044336870184843332087659150078175555514305210375051376411869399562525832803975) (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 + (69720835145879648003660480829515289044336870184843332087659150078175555514305210375051376411869399562525832803975 : Int) * 1) * (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) = (253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052 : Int) * 1 * 253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH1)) = N3.frac (253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052) (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052 : Int) * 253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 = (253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052 : Int) * 253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P00LogY ^ 2) * q11EdgeS004G004082P00LogH1)) = q11EdgeS004G004082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 0 5 q11EdgeS004G004082P00LogH1 q11EdgeS004G004082P00LogH0 q11EdgeS004G004082P00LogH1_exact hBridge32
theorem q11EdgeS004G004082P00LogP0_exact : (q11EdgeS004G004082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P00LogP0 := by
  have hBridge1 : q11EdgeS004G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P00LogP1_exact : (q11EdgeS004G004082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P00LogP1 := by
  have hBridge1 : q11EdgeS004G004082P00LogP1 = N3.frac (65988963961122314025) (80089716613637006677801) := rfl
  have hBridge2 : q11EdgeS004G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt4 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge8 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge10 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (65988963961122314025 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 1 * 80089716613637006677801 := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogP0 * (q11EdgeS004G004082P00LogY ^ 2)) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65988963961122314025 : Int) * 80089716613637006677801 = (65988963961122314025 : Int) * 80089716613637006677801 := rfl
  have hBridge19 : (q11EdgeS004G004082P00LogP0 * (q11EdgeS004G004082P00LogY ^ 2)) = q11EdgeS004G004082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 0 q11EdgeS004G004082P00LogP0 q11EdgeS004G004082P00LogP1 q11EdgeS004G004082P00LogP0_exact hBridge19
theorem q11EdgeS004G004082P00LogP2_exact : (q11EdgeS004G004082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P00LogP2 := by
  have hBridge1 : q11EdgeS004G004082P00LogP2 = N3.frac (4354543364662299561096314666770711700625) (6414362707252683560380747153523589067026195601) := rfl
  have hBridge2 : q11EdgeS004G004082P00LogP1 = N3.frac (65988963961122314025) (80089716613637006677801) := rfl
  have hBridge3 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt4 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge8 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge10 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge9.trans hBridge8
  have hInt11 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6414362707252683560380747153523589067026195601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65988963961122314025 : Int) * (65988963961122314025 : Int) * (6414362707252683560380747153523589067026195601 : Int) = (4354543364662299561096314666770711700625 : Int) * 80089716613637006677801 * 80089716613637006677801 := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogP1 * (q11EdgeS004G004082P00LogY ^ 2)) = N3.frac (4354543364662299561096314666770711700625) (6414362707252683560380747153523589067026195601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6414362707252683560380747153523589067026195601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6414362707252683560380747153523589067026195601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4354543364662299561096314666770711700625 : Int) * 6414362707252683560380747153523589067026195601 = (4354543364662299561096314666770711700625 : Int) * 6414362707252683560380747153523589067026195601 := rfl
  have hBridge19 : (q11EdgeS004G004082P00LogP1 * (q11EdgeS004G004082P00LogY ^ 2)) = q11EdgeS004G004082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 1 q11EdgeS004G004082P00LogP1 q11EdgeS004G004082P00LogP2 q11EdgeS004G004082P00LogP1_exact hBridge19
theorem q11EdgeS004G004082P00LogP3_exact : (q11EdgeS004G004082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P00LogP3 := by
  have hBridge1 : q11EdgeS004G004082P00LogP3 = N3.frac (287351805157844788398539714820521642322423405675843038765625) (513724491480948898013015574189550720919701317114269501387433010553401) := rfl
  have hBridge2 : q11EdgeS004G004082P00LogP2 = N3.frac (4354543364662299561096314666770711700625) (6414362707252683560380747153523589067026195601) := rfl
  have hBridge3 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt4 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge8 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge10 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge9.trans hBridge8
  have hInt11 : (6414362707252683560380747153523589067026195601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513724491480948898013015574189550720919701317114269501387433010553401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4354543364662299561096314666770711700625 : Int) * (65988963961122314025 : Int) * (513724491480948898013015574189550720919701317114269501387433010553401 : Int) = (287351805157844788398539714820521642322423405675843038765625 : Int) * 6414362707252683560380747153523589067026195601 * 80089716613637006677801 := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogP2 * (q11EdgeS004G004082P00LogY ^ 2)) = N3.frac (287351805157844788398539714820521642322423405675843038765625) (513724491480948898013015574189550720919701317114269501387433010553401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513724491480948898013015574189550720919701317114269501387433010553401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513724491480948898013015574189550720919701317114269501387433010553401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287351805157844788398539714820521642322423405675843038765625 : Int) * 513724491480948898013015574189550720919701317114269501387433010553401 = (287351805157844788398539714820521642322423405675843038765625 : Int) * 513724491480948898013015574189550720919701317114269501387433010553401 := rfl
  have hBridge19 : (q11EdgeS004G004082P00LogP2 * (q11EdgeS004G004082P00LogY ^ 2)) = q11EdgeS004G004082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 2 q11EdgeS004G004082P00LogP2 q11EdgeS004G004082P00LogP3 q11EdgeS004G004082P00LogP2_exact hBridge19
theorem q11EdgeS004G004082P00LogP4_exact : (q11EdgeS004G004082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P00LogP4 := by
  have hBridge1 : q11EdgeS004G004082P00LogP4 = N3.frac (18962047914724460813942779902712918935076980613998155087899974257980279625390625) (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201) := rfl
  have hBridge2 : q11EdgeS004G004082P00LogP3 = N3.frac (287351805157844788398539714820521642322423405675843038765625) (513724491480948898013015574189550720919701317114269501387433010553401) := rfl
  have hBridge3 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt4 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge8 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge10 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge9.trans hBridge8
  have hInt11 : (513724491480948898013015574189550720919701317114269501387433010553401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287351805157844788398539714820521642322423405675843038765625 : Int) * (65988963961122314025 : Int) * (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 : Int) = (18962047914724460813942779902712918935076980613998155087899974257980279625390625 : Int) * 513724491480948898013015574189550720919701317114269501387433010553401 * 80089716613637006677801 := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogP3 * (q11EdgeS004G004082P00LogY ^ 2)) = N3.frac (18962047914724460813942779902712918935076980613998155087899974257980279625390625) (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18962047914724460813942779902712918935076980613998155087899974257980279625390625 : Int) * 41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 = (18962047914724460813942779902712918935076980613998155087899974257980279625390625 : Int) * 41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 := rfl
  have hBridge19 : (q11EdgeS004G004082P00LogP3 * (q11EdgeS004G004082P00LogY ^ 2)) = q11EdgeS004G004082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 3 q11EdgeS004G004082P00LogP3 q11EdgeS004G004082P00LogP4 q11EdgeS004G004082P00LogP3_exact hBridge19
theorem q11EdgeS004G004082P00LogP5_exact : (q11EdgeS004G004082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P00LogP5 := by
  have hBridge1 : q11EdgeS004G004082P00LogP5 = N3.frac (1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625) (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001) := rfl
  have hBridge2 : q11EdgeS004G004082P00LogP4 = N3.frac (18962047914724460813942779902712918935076980613998155087899974257980279625390625) (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201) := rfl
  have hBridge3 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt4 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge8 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge10 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge9.trans hBridge8
  have hInt11 : (41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18962047914724460813942779902712918935076980613998155087899974257980279625390625 : Int) * (65988963961122314025 : Int) * (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 : Int) = (1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625 : Int) * 41144048940193975861820343506402917405220887364066534751932484934113109855574874743511751201 * 80089716613637006677801 := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogP4 * (q11EdgeS004G004082P00LogY ^ 2)) = N3.frac (1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625) (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625 : Int) * 3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 = (1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625 : Int) * 3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 := rfl
  have hBridge19 : (q11EdgeS004G004082P00LogP4 * (q11EdgeS004G004082P00LogY ^ 2)) = q11EdgeS004G004082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 4 q11EdgeS004G004082P00LogP4 q11EdgeS004G004082P00LogP5 q11EdgeS004G004082P00LogP4_exact hBridge19
theorem q11EdgeS004G004082P00LogP6_exact : (q11EdgeS004G004082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P00LogP6 := by
  have hBridge1 : q11EdgeS004G004082P00LogP6 = N3.frac (82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625) (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801) := rfl
  have hBridge2 : q11EdgeS004G004082P00LogP5 = N3.frac (1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625) (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001) := rfl
  have hBridge3 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hInt4 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge8 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge10 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge9.trans hBridge8
  have hInt11 : (3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1251285896473826970299119634884386011265499298032267887399665274174063663497494490043872644541015625 : Int) * (65988963961122314025 : Int) * (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 : Int) = (82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625 : Int) * 3295215219957747545949628477246376168833916501444515284311546215769861770713658952894287516002823524825552681789001 * 80089716613637006677801 := rfl
  have hBridge15 : (q11EdgeS004G004082P00LogP5 * (q11EdgeS004G004082P00LogY ^ 2)) = N3.frac (82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625) (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625 : Int) * 263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 = (82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625 : Int) * 263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 := rfl
  have hBridge19 : (q11EdgeS004G004082P00LogP5 * (q11EdgeS004G004082P00LogY ^ 2)) = q11EdgeS004G004082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00LogY ^ 2) 5 q11EdgeS004G004082P00LogP5 q11EdgeS004G004082P00LogP6 q11EdgeS004G004082P00LogP5_exact hBridge19
def q11EdgeS004G004082P00LogPositive : QI := ⟨((1587385583383 : Rat) / 1099511627776), ((1587385583385 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P00LogPositive_exact : logPos q11EdgeS004G004082P00LogArgument q11EdgeS004G004082P00LogK = q11EdgeS004G004082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P00LogArgument q11EdgeS004G004082P00LogK q11EdgeS004G004082P00LogDown q11EdgeS004G004082P00LogUp q11EdgeS004G004082P00LogY q11EdgeS004G004082P00LogH0 q11EdgeS004G004082P00LogP6 q11EdgeS004G004082P00LogPositive
    q11EdgeS004G004082P00LogDown_exact q11EdgeS004G004082P00LogUp_exact q11EdgeS004G004082P00LogY_exact q11EdgeS004G004082P00LogH0_exact q11EdgeS004G004082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P00LogDown = N3.frac (145562312627) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G004082P00LogUp = N3.frac (1164498501017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P00LogY = N3.frac (8123359155) (283001266099) := rfl
  have hBridge7 : q11EdgeS004G004082P00LogH0 = N3.frac (253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052) (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077) := rfl
  have hBridge8 : q11EdgeS004G004082P00LogP6 = N3.frac (82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625) (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (145562312627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145562312626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (283001266099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283001266098 rfl
  have hInt15 : (0 : Int) * 283001266099 ≤ (8123359155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8123359155 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G004082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8123359155 : Int) * (253801292771892440686125053228800480289255907481412520224076717764357531900466044583235190108629280811130082330557052 : Int) * (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 : Int) = (2061719055189387784722928432621038691226124024176965388493876256673444889456855392031861741087099112778159380195834364614011060 : Int) * 283001266099 * 253731571936746561038121392747970965000211570611227676891989058614279356344951739372860138732217411411567556497753077 := rfl
  have hBridge21 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0) = N3.frac (2061719055189387784722928432621038691226124024176965388493876256673444889456855392031861741087099112778159380195834364614011060) (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2061719055189387784722928432621038691226124024176965388493876256673444889456855392031861741087099112778159380195834364614011060 : Int) * (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 : Int) = (4123438110378775569445856865242077382452248048353930776987752513346889778913710784063723482174198225556318760391668729228022120 : Int) * 1 * 71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) = N3.frac (4123438110378775569445856865242077382452248048353930776987752513346889778913710784063723482174198225556318760391668729228022120) (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74687671580502205958294539678213062995654459223244828443371836235479266534207005270458763099396432067007001834954986909774713631055254623266164079299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8123359155 : Int) * (82571059927471994737241870060304067675510812843213702399491119046121570974792753394589809377983431954204096523681640625 : Int) * (74687671580502205958294539678213062995654459223244828443371836235479266534207005270458763099396432067007001834954986909774713631055254623266164079299 : Int) = (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875 : Int) * 283001266099 * 263912853147359536888806516951133419373085951867470865690375464723652845873012361467777106389645969055248151782068069912273730640272666801 := rfl
  have hBridge31 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) = N3.frac (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875) (74687671580502205958294539678213062995654459223244828443371836235479266534207005270458763099396432067007001834954986909774713631055254623266164079299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (283001266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8123359155 : Int) * (8123359155 : Int) * (80089716613637006677801 : Int) = (65988963961122314025 : Int) * 283001266099 * 283001266099 := rfl
  have hBridge36 : (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) = N3.frac (65988963961122314025) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G004082P00LogY ^ 2) = (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogY) := pow_two q11EdgeS004G004082P00LogY
  have hBridge38 : (q11EdgeS004G004082P00LogY ^ 2) = N3.frac (65988963961122314025) (80089716613637006677801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 80089716613637006677801 - (65988963961122314025 : Int) * 1) * (80089716613637006677801 : Int) = (80023727649675884363776 : Int) * 1 * 80089716613637006677801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2)) = N3.frac (80023727649675884363776) (80089716613637006677801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74687671580502205958294539678213062995654459223244828443371836235479266534207005270458763099396432067007001834954986909774713631055254623266164079299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (80089716613637006677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74626133566926232023247332605984644821154015848293885444397548369021785457362104268538719101688489892542896126499560934743135631742994641610367565824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (80023727649675884363776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875 : Int) * 80089716613637006677801 * (74626133566926232023247332605984644821154015848293885444397548369021785457362104268538719101688489892542896126499560934743135631742994641610367565824 : Int) = (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875 : Int) * 74687671580502205958294539678213062995654459223244828443371836235479266534207005270458763099396432067007001834954986909774713631055254623266164079299 * (80023727649675884363776 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))) = N3.frac (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875) (74626133566926232023247332605984644821154015848293885444397548369021785457362104268538719101688489892542896126499560934743135631742994641610367565824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74626133566926232023247332605984644821154015848293885444397548369021785457362104268538719101688489892542896126499560934743135631742994641610367565824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875 : Int) * (37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 : Int) = (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875 : Int) * 1 * 74626133566926232023247332605984644821154015848293885444397548369021785457362104268538719101688489892542896126499560934743135631742994641610367565824 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2)))) = N3.frac (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875) (37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G004082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G004082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G004082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1164498501017 : Int) * 137438953472 - (145562312627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G004082P00LogUp - q11EdgeS004G004082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1164498501016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (145562312627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1164498501016 : Int) = (1 : Int) * 1099511627776 * (145562312627 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G004082P00LogUp - q11EdgeS004G004082P00LogDown) / q11EdgeS004G004082P00LogDown) = N3.frac (1) (1164498501016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4123438110378775569445856865242077382452248048353930776987752513346889778913710784063723482174198225556318760391668729228022120 : Int) * 37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 - (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875 : Int) * 71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623) * (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) = (164986444162622651819968516090657838627266217930080776509423523489501234895477034209412571182800058482523330546760928112628811184696640428011974628185 : Int) * 71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 * 37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) = N3.frac (164986444162622651819968516090657838627266217930080776509423523489501234895477034209412571182800058482523330546760928112628811184696640428011974628185) (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G004082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((164986444162622651819968516090657838627266217930080776509423523489501234895477034209412571182800058482523330546760928112628811184696640428011974628185 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224) * (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 : Int) = (1977900165638443570202010194239845739720095805009124784446605055950037045124635890558334263177374507211558230381398514751408060129930127178043291188683815236698341933 : Int) * 2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) + ((q11EdgeS004G004082P00LogK : Rat) * L2.lo)) = N3.frac (1977900165638443570202010194239845739720095805009124784446605055950037045124635890558334263177374507211558230381398514751408060129930127178043291188683815236698341933) (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4123438110378775569445856865242077382452248048353930776987752513346889778913710784063723482174198225556318760391668729228022120 : Int) * 37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 + (670754375599883264454885564603691450235600330811411609008351649244506530821064987515598455480346567403503388234152929676513671875 : Int) * 71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623) * (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) = (164986444162622651923264689933039861353318594879049259845705974434458622682763188193066576929244066559925492690734299492768332972756191598195080096935 : Int) * 71806356107388774316672537952133019908350690285846771865183388858296180326100131229571687500066316151205989263135835039673036623 * 37313066783463116011623666302992322410577007924146942722198774184510892728681052134269359550844244946271448063249780467371567815871497320805183782912 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) = N3.frac (164986444162622651923264689933039861353318594879049259845705974434458622682763188193066576929244066559925492690734299492768332972756191598195080096935) (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1164498501016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((164986444162622651923264689933039861353318594879049259845705974434458622682763188193066576929244066559925492690734299492768332972756191598195080096935 : Int) * 1164498501016 + (1 : Int) * 2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224) * (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) = (164986444165089899532274007130220927737684435950633924902319868649083707292273851175325126360062615887128027296339310011524297371964564036825442348199 : Int) * 2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 * 1164498501016 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) + ((q11EdgeS004G004082P00LogUp - q11EdgeS004G004082P00LogDown) / q11EdgeS004G004082P00LogDown)) = N3.frac (164986444165089899532274007130220927737684435950633924902319868649083707292273851175325126360062615887128027296339310011524297371964564036825442348199) (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G004082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((164986444165089899532274007130220927737684435950633924902319868649083707292273851175325126360062615887128027296339310011524297371964564036825442348199 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224) * (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 : Int) = (1977900165639620045592469113442753496991008100651602757451959557855431170860879819558391117738932009687908145943269278349192717221551711975324885066313195742929649107 : Int) * 2873106142326659932895022305330408825614429610159314589609305612207338740108441014338740685415006860862901500870233095987610721822105293701999151284224 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) + ((q11EdgeS004G004082P00LogUp - q11EdgeS004G004082P00LogDown) / q11EdgeS004G004082P00LogDown)) + ((q11EdgeS004G004082P00LogK : Rat) * L2.hi)) = N3.frac (1977900165639620045592469113442753496991008100651602757451959557855431170860879819558391117738932009687908145943269278349192717221551711975324885066313195742929649107) (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1587385583383 : Int) * 1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 ≤ (1977900165638443570202010194239845739720095805009124784446605055950037045124635890558334263177374507211558230381398514751408060129930127178043291188683815236698341933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 727998979388675468649292328626413648669890602811171539644035749373375131971260334065973458370425801510001162222615271149330595679256979292757945888224670633068331008 rfl
  have hInt114 : (1977900165638443570202010194239845739720095805009124784446605055950037045124635890558334263177374507211558230381398514751408060129930127178043291188683815236698341933 : Int) * 1099511627776 < ((1587385583383 : Int)+1) * 1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642004788734312246544943618663248152484450908991174971056812645119412582084964972606475980399394822299289485699058072503209001747207718402973766111775329366931668991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) + ((q11EdgeS004G004082P00LogK : Rat) * L2.lo))) = N3.frac (1587385583383) 1099511627776 := root129_rdn_cert (1587385583383 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1587385583385 : Int)-1) * 1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 < (1977900165639620045592469113442753496991008100651602757451959557855431170860879819558391117738932009687908145943269278349192717221551711975324885066313195742929649107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651543582867579185901829010655029445909456920351140182872776097966564232965319182918104361197251780093387437445236393823621670128692545833062146337092132690074796031 rfl
  have hInt118 : (1977900165639620045592469113442753496991008100651602757451959557855431170860879819558391117738932009687908145943269278349192717221551711975324885066313195742929649107 : Int) * 1099511627776 ≤ (1587385583385 : Int) * 1370003768122987715194235947289661801154341511802346510700848394492787714056225306672449438769820623809290647921673343652539597426464697695731712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718460185255408529292406936634632355244884591451206327828072296526223481090906123754345077572568843715903210476436949828917927297772151862669565662907867309925203968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) + ((q11EdgeS004G004082P00LogUp - q11EdgeS004G004082P00LogDown) / q11EdgeS004G004082P00LogDown)) + ((q11EdgeS004G004082P00LogK : Rat) * L2.hi))) = N3.frac (1587385583385) 1099511627776 := root129_rup_cert (1587385583385 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G004082P00LogPositive.lo = N3.frac (1587385583383) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G004082P00LogPositive.hi = N3.frac (1587385583385) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1587385583383 : Int) * 1099511627776 = (1587385583383 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) + ((q11EdgeS004G004082P00LogK : Rat) * L2.lo))) = q11EdgeS004G004082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1587385583385 : Int) * 1099511627776 = (1587385583385 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P00LogY * q11EdgeS004G004082P00LogP6) / ((1 : Rat) - (q11EdgeS004G004082P00LogY ^ 2))))) + ((q11EdgeS004G004082P00LogUp - q11EdgeS004G004082P00LogDown) / q11EdgeS004G004082P00LogDown)) + ((q11EdgeS004G004082P00LogK : Rat) * L2.hi))) = q11EdgeS004G004082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G004082P00LogValue : QI := ⟨((1587385583383 : Rat) / 1099511627776), ((1587385583385 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P00LogValue_exact : logI q11EdgeS004G004082P00LogArgument = q11EdgeS004G004082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P00LogArgument q11EdgeS004G004082P00LogK q11EdgeS004G004082P00LogPositive q11EdgeS004G004082P00LogValue q11EdgeS004G004082P00LogK_exact q11EdgeS004G004082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P00LogArgument = N3.frac (481147571891124611333772714001132243172001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (481147571891124611333772714001132243172001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481147571891124611333772714001132243172000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P00LogPositive.lo = N3.frac (1587385583383) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G004082P00LogPositive.hi = N3.frac (1587385583385) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082P00LogValue.lo = N3.frac (1587385583383) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G004082P00LogValue.hi = N3.frac (1587385583385) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1587385583383 : Int) * 1099511627776 = (1587385583383 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G004082P00LogPositive.lo = q11EdgeS004G004082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1587385583385 : Int) * 1099511627776 = (1587385583385 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082P00LogPositive.hi = q11EdgeS004G004082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P00AtanMagnitude : Rat := ((221355695994525471333 : Rat) / 66801924912500000000)
def q11EdgeS004G004082P00AtanReduced : Rat := ((66801924912500000000 : Rat) / 221355695994525471333)
def q11EdgeS004G004082P00AtanRatio : Rat := ((45852003655474528667 : Rat) / 952224708890601885332)
def q11EdgeS004G004082P00AtanDown : Rat := ((1654507423 : Rat) / 34359738368)
def q11EdgeS004G004082P00AtanUp : Rat := ((52944237537 : Rat) / 1099511627776)
def q11EdgeS004G004082P00AtanIndex : Nat := 1
theorem q11EdgeS004G004082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P00AtanArgument = q11EdgeS004G004082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P00AtanArgument = N3.frac (221355695994525471333) (66801924912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (0 : Int) * 66801924912500000000 ≤ (221355695994525471333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221355695994525471333 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P00AtanMagnitude = N3.frac (221355695994525471333) (66801924912500000000) := rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (221355695994525471333 : Int) * 66801924912500000000 = (221355695994525471333 : Int) * 66801924912500000000 := rfl
  have hBridge11 : q11EdgeS004G004082P00AtanArgument = q11EdgeS004G004082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P00AtanMagnitude = q11EdgeS004G004082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P00AtanMagnitude = N3.frac (221355695994525471333) (66801924912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt5 : (1 : Int) * 66801924912500000000 < (221355695994525471333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154553771082025471332 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (66801924912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 66801924912500000000 * (221355695994525471333 : Int) = (66801924912500000000 : Int) * 1 * (221355695994525471333 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P00AtanMagnitude) = N3.frac (66801924912500000000) (221355695994525471333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P00AtanReduced = N3.frac (66801924912500000000) (221355695994525471333) := rfl
  have hInt14 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (66801924912500000000 : Int) * 221355695994525471333 = (66801924912500000000 : Int) * 221355695994525471333 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P00AtanMagnitude) = q11EdgeS004G004082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P00AtanIndex_exact : atIdx q11EdgeS004G004082P00AtanReduced = q11EdgeS004G004082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P00AtanReduced = N3.frac (66801924912500000000) (221355695994525471333) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (221355695994525471333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221355695994525471332 rfl
  have hInt12 : (1 : Int) * 221355695994525471333 ≤ (66801924912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313059703305474528667 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (221355695994525471333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221355695994525471332 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (66801924912500000000 : Int) * 8 < (3 : Int) * 221355695994525471333 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129651688683576413998 rfl
  have hBridge25 : q11EdgeS004G004082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082P00AtanIndex]
theorem q11EdgeS004G004082P00AtanRatio_exact : (q11EdgeS004G004082P00AtanReduced - (q11EdgeS004G004082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P00AtanReduced * ((q11EdgeS004G004082P00AtanIndex : Rat) / 4)) = q11EdgeS004G004082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P00AtanReduced = N3.frac (66801924912500000000) (221355695994525471333) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (885422783978101885332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((66801924912500000000 : Int) * 4 - (1 : Int) * 221355695994525471333) * (885422783978101885332 : Int) = (45852003655474528667 : Int) * 221355695994525471333 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082P00AtanReduced - ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (45852003655474528667) (885422783978101885332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66801924912500000000 : Int) * (1 : Int) * (221355695994525471333 : Int) = (16700481228125000000 : Int) * 221355695994525471333 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082P00AtanReduced * ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (16700481228125000000) (221355695994525471333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 221355695994525471333 + (16700481228125000000 : Int) * 1) * (221355695994525471333 : Int) = (238056177222650471333 : Int) * 1 * 221355695994525471333 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P00AtanReduced * ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (238056177222650471333) (221355695994525471333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (885422783978101885332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (221355695994525471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (952224708890601885332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238056177222650471333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (45852003655474528667 : Int) * 221355695994525471333 * (952224708890601885332 : Int) = (45852003655474528667 : Int) * 885422783978101885332 * (238056177222650471333 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P00AtanReduced - ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P00AtanReduced * ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (45852003655474528667) (952224708890601885332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P00AtanRatio = N3.frac (45852003655474528667) (952224708890601885332) := rfl
  have hInt35 : (952224708890601885332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (952224708890601885332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (45852003655474528667 : Int) * 952224708890601885332 = (45852003655474528667 : Int) * 952224708890601885332 := rfl
  have hBridge38 : ((q11EdgeS004G004082P00AtanReduced - ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P00AtanReduced * ((q11EdgeS004G004082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P00AtanDown_exact : rdn q11EdgeS004G004082P00AtanRatio = q11EdgeS004G004082P00AtanDown := by
  have hBridge1 : q11EdgeS004G004082P00AtanRatio = N3.frac (45852003655474528667) (952224708890601885332) := rfl
  have hInt2 : 0 < (952224708890601885332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52944237536 : Int) * 952224708890601885332 ≤ (45852003655474528667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869424053332703232640 rfl
  have hInt4 : (45852003655474528667 : Int) * 1099511627776 < ((52944237536 : Int)+1) * 952224708890601885332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82800655557898652691 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P00AtanRatio) = N3.frac (52944237536) 1099511627776 := root129_rdn_cert (52944237536 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52944237536 : Int) * 34359738368 = (1654507423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P00AtanRatio) = q11EdgeS004G004082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P00AtanUp_exact : rup q11EdgeS004G004082P00AtanRatio = q11EdgeS004G004082P00AtanUp := by
  have hBridge1 : q11EdgeS004G004082P00AtanRatio = N3.frac (45852003655474528667) (952224708890601885332) := rfl
  have hInt2 : 0 < (952224708890601885332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52944237537 : Int)-1) * 952224708890601885332 < (45852003655474528667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869424053332703232639 rfl
  have hInt4 : (45852003655474528667 : Int) * 1099511627776 ≤ (52944237537 : Int) * 952224708890601885332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82800655557898652692 rfl
  have hBridge5 : (rup q11EdgeS004G004082P00AtanRatio) = N3.frac (52944237537) 1099511627776 := root129_rup_cert (52944237537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P00AtanUp = N3.frac (52944237537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52944237537 : Int) * 1099511627776 = (52944237537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P00AtanRatio) = q11EdgeS004G004082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P00AtanH0 : Rat := ((7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS004G004082P00AtanH1 : Rat := ((2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS004G004082P00AtanH2 : Rat := ((1138449448789491659577438854763270129643071261622429840294422205957 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS004G004082P00AtanH3 : Rat := ((137737488601573216969175687281541726817396415 : Rat) / (693 * 2 ^ 140))
def q11EdgeS004G004082P00AtanH4 : Rat := ((12961871274576665429303 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G004082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P00AtanP1 : Rat := ((2737394812762100929 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G004082P00AtanP2 : Rat := ((7493330360936857603110758521982663041 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G004082P00AtanP3 : Rat := ((20512203660341315491712029929131552121875197717440065089 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G004082P00AtanP4 : Rat := ((56149999898138096641651056719309268253395717978487685498090671374147367681 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G004082P00AtanP5 : Rat := ((153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G004082P00AtanP6 : Rat := ((420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G004082P00AtanH6_exact : hsum (-q11EdgeS004G004082P00AtanDown ^ 2) 6 0 = q11EdgeS004G004082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge8 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (-2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P00AtanH5_exact : hsum (-q11EdgeS004G004082P00AtanDown ^ 2) 5 1 = q11EdgeS004G004082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge8 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (-2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2737394812762100929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH6)) = q11EdgeS004G004082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P00AtanDown ^ 2) 5 0 q11EdgeS004G004082P00AtanH6 q11EdgeS004G004082P00AtanH5 q11EdgeS004G004082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4bd0bf60d4a1f3bc : q11EdgeS004G004082P00AtanH4 = N3.frac (12961871274576665429303) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanH4_exact : hsum (-q11EdgeS004G004082P00AtanDown ^ 2) 4 2 = q11EdgeS004G004082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge8 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (-2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P00AtanH4 = N3.frac (12961871274576665429303) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_4bd0bf60d4a1f3bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2737394812762100929 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2737394812762100929 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH5) = N3.frac (-2737394812762100929) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2737394812762100929 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12961871274576665429303 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH5)) = N3.frac (12961871274576665429303) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12961871274576665429303 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12961871274576665429303 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH5)) = q11EdgeS004G004082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P00AtanDown ^ 2) 4 1 q11EdgeS004G004082P00AtanH5 q11EdgeS004G004082P00AtanH4 q11EdgeS004G004082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b2b88bea2db7d04 : q11EdgeS004G004082P00AtanH3 = N3.frac (137737488601573216969175687281541726817396415) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanH3_exact : hsum (-q11EdgeS004G004082P00AtanDown ^ 2) 3 3 = q11EdgeS004G004082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge8 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (-2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P00AtanH3 = N3.frac (137737488601573216969175687281541726817396415) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_5b2b88bea2db7d04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P00AtanH4 = N3.frac (12961871274576665429303) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_4bd0bf60d4a1f3bc
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2737394812762100929 : Int) * (12961871274576665429303 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-35481759190716245582367075781430000122487 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH4) = N3.frac (-35481759190716245582367075781430000122487) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-35481759190716245582367075781430000122487 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137737488601573216969175687281541726817396415 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH4)) = N3.frac (137737488601573216969175687281541726817396415) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137737488601573216969175687281541726817396415 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137737488601573216969175687281541726817396415 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH4)) = q11EdgeS004G004082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P00AtanDown ^ 2) 3 2 q11EdgeS004G004082P00AtanH4 q11EdgeS004G004082P00AtanH3 q11EdgeS004G004082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7dde983569150fb : q11EdgeS004G004082P00AtanH2 = N3.frac (1138449448789491659577438854763270129643071261622429840294422205957) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanH2_exact : hsum (-q11EdgeS004G004082P00AtanDown ^ 2) 2 4 = q11EdgeS004G004082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge8 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (-2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P00AtanH2 = N3.frac (1138449448789491659577438854763270129643071261622429840294422205957) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f7dde983569150fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P00AtanH3 = N3.frac (137737488601573216969175687281541726817396415) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_5b2b88bea2db7d04
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2737394812762100929 : Int) * (137737488601573216969175687281541726817396415 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-377041886820825527190957749794754061992938652328201001232769535 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH3) = N3.frac (-377041886820825527190957749794754061992938652328201001232769535) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-377041886820825527190957749794754061992938652328201001232769535 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138449448789491659577438854763270129643071261622429840294422205957 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH3)) = N3.frac (1138449448789491659577438854763270129643071261622429840294422205957) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138449448789491659577438854763270129643071261622429840294422205957 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138449448789491659577438854763270129643071261622429840294422205957 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH3)) = q11EdgeS004G004082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P00AtanDown ^ 2) 2 3 q11EdgeS004G004082P00AtanH3 q11EdgeS004G004082P00AtanH2 q11EdgeS004G004082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_736a14947e8e3e2f : q11EdgeS004G004082P00AtanH1 = N3.frac (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanH1_exact : hsum (-q11EdgeS004G004082P00AtanDown ^ 2) 1 5 = q11EdgeS004G004082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge8 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (-2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P00AtanH1 = N3.frac (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_736a14947e8e3e2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P00AtanH2 = N3.frac (1138449448789491659577438854763270129643071261622429840294422205957) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f7dde983569150fb
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2737394812762100929 : Int) * (1138449448789491659577438854763270129643071261622429840294422205957 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-3116385615708227531586560752477915039695294924190469194551595727649988091762059034053 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH2) = N3.frac (-3116385615708227531586560752477915039695294924190469194551595727649988091762059034053) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-3116385615708227531586560752477915039695294924190469194551595727649988091762059034053 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH2)) = N3.frac (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH2)) = q11EdgeS004G004082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P00AtanDown ^ 2) 1 4 q11EdgeS004G004082P00AtanH2 q11EdgeS004G004082P00AtanH1 q11EdgeS004G004082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_894fc334060dff98 : q11EdgeS004G004082P00AtanH0 = N3.frac (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanH0_exact : hsum (-q11EdgeS004G004082P00AtanDown ^ 2) 0 6 = q11EdgeS004G004082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge8 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (-2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P00AtanH0 = N3.frac (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_894fc334060dff98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P00AtanH1 = N3.frac (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_736a14947e8e3e2f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2737394812762100929 : Int) * (2240666184905008849380391941628686422132284604181030677851291737520784461320253756359227 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-6133587991690417718202967336406990815419093548549327144101730073555830283602891297962189952367430554421883 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH1) = N3.frac (-6133587991690417718202967336406990815419093548549327144101730073555830283602891297962189952367430554421883) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-6133587991690417718202967336406990815419093548549327144101730073555830283602891297962189952367430554421883 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH1)) = N3.frac (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P00AtanDown ^ 2)) * q11EdgeS004G004082P00AtanH1)) = q11EdgeS004G004082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P00AtanDown ^ 2) 0 5 q11EdgeS004G004082P00AtanH1 q11EdgeS004G004082P00AtanH0 q11EdgeS004G004082P00AtanH1_exact hBridge33
theorem q11EdgeS004G004082P00AtanP0_exact : (q11EdgeS004G004082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c498ee1dff58fe0 : q11EdgeS004G004082P00AtanP1 = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanP1_exact : (q11EdgeS004G004082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P00AtanP1 = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_2c498ee1dff58fe0
  have hBridge2 : q11EdgeS004G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge10 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2737394812762100929 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00AtanP0 * (q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2737394812762100929 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2737394812762100929 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P00AtanP0 * (q11EdgeS004G004082P00AtanDown ^ 2)) = q11EdgeS004G004082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00AtanDown ^ 2) 0 q11EdgeS004G004082P00AtanP0 q11EdgeS004G004082P00AtanP1 q11EdgeS004G004082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_948faccb3f36aa88 : q11EdgeS004G004082P00AtanP2 = N3.frac (7493330360936857603110758521982663041) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanP2_exact : (q11EdgeS004G004082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P00AtanP2 = N3.frac (7493330360936857603110758521982663041) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_948faccb3f36aa88
  have hBridge2 : q11EdgeS004G004082P00AtanP1 = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_2c498ee1dff58fe0
  have hBridge3 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge10 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2737394812762100929 : Int) * (2737394812762100929 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (7493330360936857603110758521982663041 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00AtanP1 * (q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (7493330360936857603110758521982663041) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7493330360936857603110758521982663041 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (7493330360936857603110758521982663041 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P00AtanP1 * (q11EdgeS004G004082P00AtanDown ^ 2)) = q11EdgeS004G004082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00AtanDown ^ 2) 1 q11EdgeS004G004082P00AtanP1 q11EdgeS004G004082P00AtanP2 q11EdgeS004G004082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f31ffd76b2c6a2d3 : q11EdgeS004G004082P00AtanP3 = N3.frac (20512203660341315491712029929131552121875197717440065089) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanP3_exact : (q11EdgeS004G004082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P00AtanP3 = N3.frac (20512203660341315491712029929131552121875197717440065089) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f31ffd76b2c6a2d3
  have hBridge2 : q11EdgeS004G004082P00AtanP2 = N3.frac (7493330360936857603110758521982663041) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_948faccb3f36aa88
  have hBridge3 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge10 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7493330360936857603110758521982663041 : Int) * (2737394812762100929 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (20512203660341315491712029929131552121875197717440065089 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00AtanP2 * (q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (20512203660341315491712029929131552121875197717440065089) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20512203660341315491712029929131552121875197717440065089 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (20512203660341315491712029929131552121875197717440065089 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P00AtanP2 * (q11EdgeS004G004082P00AtanDown ^ 2)) = q11EdgeS004G004082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00AtanDown ^ 2) 2 q11EdgeS004G004082P00AtanP2 q11EdgeS004G004082P00AtanP3 q11EdgeS004G004082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24d8187c65281c63 : q11EdgeS004G004082P00AtanP4 = N3.frac (56149999898138096641651056719309268253395717978487685498090671374147367681) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanP4_exact : (q11EdgeS004G004082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P00AtanP4 = N3.frac (56149999898138096641651056719309268253395717978487685498090671374147367681) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_24d8187c65281c63
  have hBridge2 : q11EdgeS004G004082P00AtanP3 = N3.frac (20512203660341315491712029929131552121875197717440065089) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f31ffd76b2c6a2d3
  have hBridge3 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge10 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20512203660341315491712029929131552121875197717440065089 : Int) * (2737394812762100929 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (56149999898138096641651056719309268253395717978487685498090671374147367681 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00AtanP3 * (q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (56149999898138096641651056719309268253395717978487685498090671374147367681) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56149999898138096641651056719309268253395717978487685498090671374147367681 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (56149999898138096641651056719309268253395717978487685498090671374147367681 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P00AtanP3 * (q11EdgeS004G004082P00AtanDown ^ 2)) = q11EdgeS004G004082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00AtanDown ^ 2) 3 q11EdgeS004G004082P00AtanP3 q11EdgeS004G004082P00AtanP4 q11EdgeS004G004082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8169fc1970311018 : q11EdgeS004G004082P00AtanP5 = N3.frac (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanP5_exact : (q11EdgeS004G004082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P00AtanP5 = N3.frac (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8169fc1970311018
  have hBridge2 : q11EdgeS004G004082P00AtanP4 = N3.frac (56149999898138096641651056719309268253395717978487685498090671374147367681) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_24d8187c65281c63
  have hBridge3 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge10 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56149999898138096641651056719309268253395717978487685498090671374147367681 : Int) * (2737394812762100929 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00AtanP4 * (q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P00AtanP4 * (q11EdgeS004G004082P00AtanDown ^ 2)) = q11EdgeS004G004082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00AtanDown ^ 2) 4 q11EdgeS004G004082P00AtanP4 q11EdgeS004G004082P00AtanP5 q11EdgeS004G004082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1fe0166ce9e84f8d : q11EdgeS004G004082P00AtanP6 = N3.frac (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanP6_exact : (q11EdgeS004G004082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P00AtanP6 = N3.frac (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_1fe0166ce9e84f8d
  have hBridge2 : q11EdgeS004G004082P00AtanP5 = N3.frac (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8169fc1970311018
  have hBridge3 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1654507423 : Int) * (1654507423 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2737394812762100929 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P00AtanDown ^ 2) = (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanDown) := pow_two q11EdgeS004G004082P00AtanDown
  have hBridge10 : (q11EdgeS004G004082P00AtanDown ^ 2) = N3.frac (2737394812762100929) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153704718457755721292131174598648981559979025351550401964388506858342643593897286464594675649 : Int) * (2737394812762100929 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P00AtanP5 * (q11EdgeS004G004082P00AtanDown ^ 2)) = N3.frac (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P00AtanP5 * (q11EdgeS004G004082P00AtanDown ^ 2)) = q11EdgeS004G004082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P00AtanDown ^ 2) 5 q11EdgeS004G004082P00AtanP5 q11EdgeS004G004082P00AtanP6 q11EdgeS004G004082P00AtanP5_exact hBridge19
def q11EdgeS004G004082P00AtanSeries : QI := ⟨((201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457 : Rat) / (45045 * 2 ^ 455)), ((201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS004G004082P00AtanShifted : QI := ⟨((117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457 : Rat) / (4295825958251953125 * 2 ^ 455)), ((117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G004082P00AtanPositive : QI := ⟨((510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361 : Rat) / (4295825958251953125 * 2 ^ 455)), ((510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G004082P00AtanValue : QI := ⟨((1404848563101 : Rat) / 1099511627776), ((1404848563103 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3364ad5d935e859e : q11EdgeS004G004082P00AtanSeries.lo = N3.frac (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1159eace749f5414 : q11EdgeS004G004082P00AtanSeries.hi = N3.frac (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanSeries_exact : atser q11EdgeS004G004082P00AtanRatio = q11EdgeS004G004082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P00AtanRatio q11EdgeS004G004082P00AtanDown q11EdgeS004G004082P00AtanUp q11EdgeS004G004082P00AtanH0 q11EdgeS004G004082P00AtanP6 q11EdgeS004G004082P00AtanSeries
    q11EdgeS004G004082P00AtanDown_exact q11EdgeS004G004082P00AtanUp_exact q11EdgeS004G004082P00AtanH0_exact q11EdgeS004G004082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P00AtanDown = N3.frac (1654507423) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G004082P00AtanUp = N3.frac (52944237537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P00AtanH0 = N3.frac (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_894fc334060dff98
  have hBridge7 : q11EdgeS004G004082P00AtanP6 = N3.frac (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_1fe0166ce9e84f8d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1654507423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1654507423 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1654507423 : Int) * (7940839116413907370013291434885324259044678593919544766606643598402131935362996968664652096574218073357350277 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (13138177262955570884121398287680090140351395622289089481131494354671758226083434684182165291494556672790494564907606171 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanH0) = N3.frac (13138177262955570884121398287680090140351395622289089481131494354671758226083434684182165291494556672790494564907606171) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1654507423 : Int) * (420750499003319661356736896221606152882861841817914430934762820353837477485965266912284307549642060908556577921 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (696134823831946481356567445856628032927167766771191240360385915019839593036124912426550676727297730766224982385772407583 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanP6) = N3.frac (696134823831946481356567445856628032927167766771191240360385915019839593036124912426550676727297730766224982385772407583) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (696134823831946481356567445856628032927167766771191240360385915019839593036124912426550676727297730766224982385772407583 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (696134823831946481356567445856628032927167766771191240360385915019839593036124912426550676727297730766224982385772407583 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanP6) / (13 : Rat)) = N3.frac (696134823831946481356567445856628032927167766771191240360385915019839593036124912426550676727297730766224982385772407583) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((13138177262955570884121398287680090140351395622289089481131494354671758226083434684182165291494556672790494564907606171 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (696134823831946481356567445856628032927167766771191240360385915019839593036124912426550676727297730766224982385772407583 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanH0) - ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanP6) / (13 : Rat))) = N3.frac (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((13138177262955570884121398287680090140351395622289089481131494354671758226083434684182165291494556672790494564907606171 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (696134823831946481356567445856628032927167766771191240360385915019839593036124912426550676727297730766224982385772407583 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (201640685845889686220356164713755818825553657197348505257668928979319132660864914424792773893486784007582509994057344015770490899195478058647 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanH0) + ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanP6) / (13 : Rat))) = N3.frac (201640685845889686220356164713755818825553657197348505257668928979319132660864914424792773893486784007582509994057344015770490899195478058647) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52944237537 : Int) * 34359738368 - (1654507423 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS004G004082P00AtanUp - q11EdgeS004G004082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((201640685845889686220356164713755818825553657197348505257668928979319132660864914424792773893486784007582509994057344015770490899195478058647 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanH0) + ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P00AtanUp - q11EdgeS004G004082P00AtanDown)) = N3.frac (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082P00AtanSeries.lo = N3.frac (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3364ad5d935e859e
  have hBridge52 : q11EdgeS004G004082P00AtanSeries.hi = N3.frac (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1159eace749f5414
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanH0) - ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanP6) / (13 : Rat))) = q11EdgeS004G004082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanH0) + ((q11EdgeS004G004082P00AtanDown * q11EdgeS004G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P00AtanUp - q11EdgeS004G004082P00AtanDown)) = q11EdgeS004G004082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f02f316b89e80fcb : q11EdgeS004G004082P00AtanShifted.lo = N3.frac (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_390cead739175f01 : q11EdgeS004G004082P00AtanShifted.hi = N3.frac (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanShifted_exact : atanS q11EdgeS004G004082P00AtanReduced = q11EdgeS004G004082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P00AtanReduced q11EdgeS004G004082P00AtanRatio q11EdgeS004G004082P00AtanIndex q11EdgeS004G004082P00AtanSeries q11EdgeS004G004082P00AtanShifted
    q11EdgeS004G004082P00AtanIndex_exact q11EdgeS004G004082P00AtanRatio_exact q11EdgeS004G004082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P00AtanSeries.lo = N3.frac (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3364ad5d935e859e
  have hBridge9 : q11EdgeS004G004082P00AtanSeries.hi = N3.frac (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1159eace749f5414
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (201640685845889681396141835558366703024541257410916237072396305254963836963390523337304394153141140891586320273884069805831362965792693508457 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082P00AtanSeries.lo) = N3.frac (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (201640685849701176282968228475648814031996687147949527842517063062221789298706272359671448398791826949567402794820191522415889577571825133207 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082P00AtanSeries.hi) = N3.frac (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P00AtanShifted.lo = N3.frac (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f02f316b89e80fcb
  have hBridge21 : q11EdgeS004G004082P00AtanShifted.hi = N3.frac (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_390cead739175f01
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082P00AtanSeries.lo) = q11EdgeS004G004082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082P00AtanSeries.hi) = q11EdgeS004G004082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_26c6221962b5cc29 : q11EdgeS004G004082P00AtanPositive.lo = N3.frac (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8756d185f5a36adc : q11EdgeS004G004082P00AtanPositive.hi = N3.frac (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P00AtanPositive_exact : atanP q11EdgeS004G004082P00AtanMagnitude = q11EdgeS004G004082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P00AtanMagnitude q11EdgeS004G004082P00AtanReduced q11EdgeS004G004082P00AtanShifted q11EdgeS004G004082P00AtanPositive
    q11EdgeS004G004082P00AtanReduced_exact q11EdgeS004G004082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P00AtanMagnitude = N3.frac (221355695994525471333) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (1 : Int) * 66801924912500000000 < (221355695994525471333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154553771082025471332 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P00AtanShifted.lo = N3.frac (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f02f316b89e80fcb
  have hBridge24 : q11EdgeS004G004082P00AtanShifted.hi = N3.frac (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_390cead739175f01
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (117139033345458837993690030054716962299274583683136029540939744951085408162326143977149903735702133886585494765559748617235214978961737972835706231827340519 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P00AtanShifted.hi) = N3.frac (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (117139033345095345514822694906547312433364743269644783048734081248039470214689257486898116568218222708113402981457985793355994889532624376786005215461106457 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P00AtanShifted.lo) = N3.frac (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P00AtanPositive.lo = N3.frac (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_26c6221962b5cc29
  have hBridge46 : q11EdgeS004G004082P00AtanPositive.hi = N3.frac (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8756d185f5a36adc
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P00AtanShifted.hi) = q11EdgeS004G004082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P00AtanShifted.lo) = q11EdgeS004G004082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P00AtanValue_exact : atanI q11EdgeS004G004082P00AtanArgument = q11EdgeS004G004082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P00AtanArgument q11EdgeS004G004082P00AtanMagnitude q11EdgeS004G004082P00AtanPositive q11EdgeS004G004082P00AtanValue
    q11EdgeS004G004082P00AtanMagnitude_exact q11EdgeS004G004082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P00AtanArgument = N3.frac (221355695994525471333) (66801924912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66801924912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66801924912499999999 rfl
  have hInt7 : (0 : Int) * 66801924912500000000 ≤ (221355695994525471333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221355695994525471333 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P00AtanPositive.lo = N3.frac (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_26c6221962b5cc29
  have hBridge10 : q11EdgeS004G004082P00AtanPositive.hi = N3.frac (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8756d185f5a36adc
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1404848563101 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 353981416274403354924823470828964641337546555554551209784444978633211623100706051694930157451260793406779517657095769466004414146339509487144883527285211136 rfl
  have hInt13 : (510651239179389393666784953486475621175534369763236083019931964689801533910661367832794872034558983413883923010398188274970538758877059728923373555050734361 : Int) * 1099511627776 < ((1404848563101 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45682284114947382194247463330156016010595230238420494626928630034902350691628048112543913342214301938490841055724786991711236859043146512855116472714788863 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P00AtanPositive.lo) = N3.frac (1404848563101) 1099511627776 := root129_rdn_cert (1404848563101 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1404848563103 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 353981925205983996215475377464228486034072490322091452205919640364311948759484109862304954139375103132148669472773960613537514453461761147503588781512982527 rfl
  have hInt17 : (510651239179752886147650607136592024727039564847522932798878337321812330380355122366387229071004565091393385148467326575576110641870276107261652826443881703 : Int) * 1099511627776 ≤ (1404848563103 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45681775183366740903595556694892171314069295470880252205453968303802025032849989945169116654099992213121689240046595844178136551920894852496411218487017472 rfl
  have hBridge18 : (rup q11EdgeS004G004082P00AtanPositive.hi) = N3.frac (1404848563103) 1099511627776 := root129_rup_cert (1404848563103 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P00AtanValue.lo = N3.frac (1404848563101) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G004082P00AtanValue.hi = N3.frac (1404848563103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1404848563101 : Int) * 1099511627776 = (1404848563101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P00AtanPositive.lo) = q11EdgeS004G004082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1404848563103 : Int) * 1099511627776 = (1404848563103 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P00AtanPositive.hi) = q11EdgeS004G004082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P00 : EV := ⟨⟨((232800559721 : Rat) / 1099511627776), ((232800559725 : Rat) / 1099511627776)⟩, ⟨((1587385583383 : Rat) / 2199023255552), ((1587385583385 : Rat) / 2199023255552)⟩, ⟨((1404848563101 : Rat) / 1099511627776), ((1404848563103 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G004082P00AtU_exact : edge q11EdgeS004G004082P00U q11EdgeS004G004082Y = q11EdgeS004G004082P00 := by
  refine q11Edge082_exact q11EdgeS004G004082P00U q11EdgeS004G004082Y q11EdgeS004G004082P00LogArgument q11EdgeS004G004082P00AtanArgument q11EdgeS004G004082P00LogValue q11EdgeS004G004082P00AtanValue q11EdgeS004G004082P00
    q11EdgeS004G004082P00LogArgument_exact q11EdgeS004G004082P00AtanArgument_exact q11EdgeS004G004082P00LogValue_exact q11EdgeS004G004082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P00U = N3.frac (664067087983576413999) (337007526277920005000) := rfl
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
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (664067087983576413999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 664067087983576413999 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P00LogValue.lo = N3.frac (1587385583383) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G004082P00LogValue.hi = N3.frac (1587385583385) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1587385583383 : Int) * (2199023255552 : Int) = (1587385583383 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.lo) = N3.frac (1587385583383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1587385583385 : Int) * (2199023255552 : Int) = (1587385583385 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.hi) = N3.frac (1587385583385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P00AtanValue.lo = N3.frac (1404848563101) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G004082P00AtanValue.hi = N3.frac (1404848563103) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1587385583383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-611637672169 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.lo) - (1 : Rat)) = N3.frac (-611637672169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (664067087983576413999 : Int) * (-611637672169 : Int) * (741087387581197838530128117760000 : Int) = (-406168447858321189961680984293831 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.lo) - (1 : Rat))) = N3.frac (-406168447858321189961680984293831) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (1404848563101 : Int) * (2315898086191243245406650368 : Int) = (1759623529231997252881171875 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.lo) = N3.frac (1759623529231997252881171875) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-406168447858321189961680984293831 : Int) * 2315898086191243245406650368 + (1759623529231997252881171875 : Int) * 741087387581197838530128117760000) * (741087387581197838530128117760000 : Int) = (156911081495917930960294015706169 : Int) * 741087387581197838530128117760000 * 2315898086191243245406650368 := rfl
  have hBridge57 : ((q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.lo)) = N3.frac (156911081495917930960294015706169) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1587385583385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-611637672167 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.hi) - (1 : Rat)) = N3.frac (-611637672167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (664067087983576413999 : Int) * (-611637672167 : Int) * (741087387581197838530128117760000 : Int) = (-406168447856993055785713831465833 : Int) * 337007526277920005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.hi) - (1 : Rat))) = N3.frac (-406168447856993055785713831465833) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (1404848563103 : Int) * (2315898086191243245406650368 : Int) = (1759623529234502325065390625 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.hi) = N3.frac (1759623529234502325065390625) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (741087387581197838530128117760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-406168447856993055785713831465833 : Int) * 2315898086191243245406650368 + (1759623529234502325065390625 : Int) * 741087387581197838530128117760000) * (741087387581197838530128117760000 : Int) = (156911081498047688235211168534167 : Int) * 741087387581197838530128117760000 * 2315898086191243245406650368 := rfl
  have hBridge77 : ((q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.hi)) = N3.frac (156911081498047688235211168534167) (741087387581197838530128117760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (741087387581197838530128117760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (232800559721 : Int) * 741087387581197838530128117760000 ≤ (156911081495917930960294015706169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592796224009654296273386569990144 rfl
  have hInt80 : (156911081495917930960294015706169 : Int) * 1099511627776 < ((232800559721 : Int)+1) * 741087387581197838530128117760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148291163571543542256741547769855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.lo))) = N3.frac (232800559721) 1099511627776 := root129_rdn_cert (232800559721 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (741087387581197838530128117760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((232800559725 : Int)-1) * 741087387581197838530128117760000 < (156911081498047688235211168534167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711226949377997422138444943982591 rfl
  have hInt84 : (156911081498047688235211168534167 : Int) * 1099511627776 ≤ (232800559725 : Int) * 741087387581197838530128117760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29860438203200416391683173777408 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.hi))) = N3.frac (232800559725) 1099511627776 := root129_rup_cert (232800559725 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P00.g.lo = N3.frac (232800559721) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (232800559721 : Int) * 1099511627776 = (232800559721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.lo))) = q11EdgeS004G004082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P00.g.hi = N3.frac (232800559725) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (232800559725 : Int) * 1099511627776 = (232800559725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P00AtanValue.hi))) = q11EdgeS004G004082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P00.l.lo = N3.frac (1587385583383) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1587385583383 : Int) * 2199023255552 = (1587385583383 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.lo) = q11EdgeS004G004082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P00.l.hi = N3.frac (1587385583385) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1587385583385 : Int) * 2199023255552 = (1587385583385 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P00LogValue.hi) = q11EdgeS004G004082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P00.a.lo = N3.frac (1404848563101) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1404848563101 : Int) * 1099511627776 = (1404848563101 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G004082P00AtanValue.lo = q11EdgeS004G004082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P00.a.hi = N3.frac (1404848563103) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1404848563103 : Int) * 1099511627776 = (1404848563103 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G004082P00AtanValue.hi = q11EdgeS004G004082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P00_exact : edge (q11EdgeS004G004082X - pinnedEdge 0) q11EdgeS004G004082Y = q11EdgeS004G004082P00 := by
  rw [q11EdgeS004G004082P00U_exact]
  exact q11EdgeS004G004082P00AtU_exact

end Li2Lean.P0.Q11Data
end
