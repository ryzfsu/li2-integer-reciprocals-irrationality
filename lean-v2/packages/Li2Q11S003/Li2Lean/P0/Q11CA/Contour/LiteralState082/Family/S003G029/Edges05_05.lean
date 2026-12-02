/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G029.Coordinates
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
def q11EdgeS003G029082P05U : Rat := ((3742655601944656239277 : Rat) / 2583734293850315802500)
def q11EdgeS003G029082P05LogArgument : Rat := ((15105248480718819881517320891358964677482729 : Rat) / 6675682901218190047321167228981219006250000)
def q11EdgeS003G029082P05AtanArgument : Rat := ((3742655601944656239277 : Rat) / 1047748789525000000000)
theorem q11EdgeS003G029082P05U_exact : q11EdgeS003G029082X - pinnedEdge 5 = q11EdgeS003G029082P05U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (28 : Int) * 5167468587700631605000) * (2583734293850315802500 : Int) = (3742655601944656239277 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 5) = N3.frac (3742655601944656239277) (2583734293850315802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P05U = N3.frac (3742655601944656239277) (2583734293850315802500) := rfl
  have hInt9 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3742655601944656239277 : Int) * 2583734293850315802500 = (3742655601944656239277 : Int) * 2583734293850315802500 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 5) = q11EdgeS003G029082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P05LogArgument_exact : q11EdgeS003G029082P05U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P05LogArgument := by
  have hBridge1 : q11EdgeS003G029082P05U = N3.frac (3742655601944656239277) (2583734293850315802500) := rfl
  have hInt2 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3742655601944656239277 : Int) * (3742655601944656239277 : Int) * (6675682901218190047321167228981219006250000 : Int) = (14007470954767717131791695891358964677482729 : Int) * 2583734293850315802500 * 2583734293850315802500 := rfl
  have hBridge6 : (q11EdgeS003G029082P05U * q11EdgeS003G029082P05U) = N3.frac (14007470954767717131791695891358964677482729) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05U ^ 2) = (q11EdgeS003G029082P05U * q11EdgeS003G029082P05U) := pow_two q11EdgeS003G029082P05U
  have hBridge8 : (q11EdgeS003G029082P05U ^ 2) = N3.frac (14007470954767717131791695891358964677482729) (6675682901218190047321167228981219006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt10 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419099515810000000 : Int) * (419099515810000000 : Int) * (1068109264194910407571386756636995041 : Int) = (175644404152176439956100000000000000 : Int) * 1033493717540126321 * 1033493717540126321 := rfl
  have hBridge14 : (q11EdgeS003G029082Y * q11EdgeS003G029082Y) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G029082Y ^ 2) = (q11EdgeS003G029082Y * q11EdgeS003G029082Y) := pow_two q11EdgeS003G029082Y
  have hBridge16 : (q11EdgeS003G029082Y ^ 2) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := hBridge15.trans hBridge14
  have hInt17 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14007470954767717131791695891358964677482729 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 6675682901218190047321167228981219006250000) * (6675682901218190047321167228981219006250000 : Int) = (15105248480718819881517320891358964677482729 : Int) * 6675682901218190047321167228981219006250000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P05U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (15105248480718819881517320891358964677482729) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P05LogArgument = N3.frac (15105248480718819881517320891358964677482729) (6675682901218190047321167228981219006250000) := rfl
  have hInt23 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15105248480718819881517320891358964677482729 : Int) * 6675682901218190047321167228981219006250000 = (15105248480718819881517320891358964677482729 : Int) * 6675682901218190047321167228981219006250000 := rfl
  have hBridge26 : ((q11EdgeS003G029082P05U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P05AtanArgument_exact : q11EdgeS003G029082P05U / q11EdgeS003G029082Y = q11EdgeS003G029082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P05U = N3.frac (3742655601944656239277) (2583734293850315802500) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3742655601944656239277 : Int) * 1033493717540126321 * (1047748789525000000000 : Int) = (3742655601944656239277 : Int) * 2583734293850315802500 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P05U / q11EdgeS003G029082Y) = N3.frac (3742655601944656239277) (1047748789525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P05AtanArgument = N3.frac (3742655601944656239277) (1047748789525000000000) := rfl
  have hInt10 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3742655601944656239277 : Int) * 1047748789525000000000 = (3742655601944656239277 : Int) * 1047748789525000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P05U / q11EdgeS003G029082Y) = q11EdgeS003G029082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P05LogK : Int := 1
def q11EdgeS003G029082P05LogDown : Rat := ((1243947367689 : Rat) / 1099511627776)
def q11EdgeS003G029082P05LogUp : Rat := ((621973683845 : Rat) / 549755813888)
def q11EdgeS003G029082P05LogY : Rat := ((144435739913 : Rat) / 2343458995465)
theorem q11EdgeS003G029082P05LogK_exact : logRed q11EdgeS003G029082P05LogArgument = q11EdgeS003G029082P05LogK := by
  have hBridge1 : q11EdgeS003G029082P05LogArgument = N3.frac (15105248480718819881517320891358964677482729) (6675682901218190047321167228981219006250000) := rfl
  have hInt2 : (6675682901218190047321167228981219006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2621418926113493467874362811913886062637369 : Int) * 15105248480718819881517320891358964677482729 + (-5931555593177987163865090911112859452008910 : Int) * 6675682901218190047321167228981219006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P05LogArgument.num = (15105248480718819881517320891358964677482729 : Int) ∧ q11EdgeS003G029082P05LogArgument.den = (6675682901218190047321167228981219006250000 : Nat) := N3.canonical hInt2 (2621418926113493467874362811913886062637369) (-5931555593177987163865090911112859452008910) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15105248480718819881517320891358964677482729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15105248480718819881517320891358964677482729 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15105248480718819881517320891358964677482729 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6675682901218190047321167228981219006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6675682901218190047321167228981219006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6675682901218190047321167228981219006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13351365802436380094642334457962438012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15105248480718819881517320891358964677482729 : Int) * 1 * (13351365802436380094642334457962438012500000 : Int) = (15105248480718819881517320891358964677482729 : Int) * 6675682901218190047321167228981219006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P05LogArgument / pow2z (1 : Int)) = N3.frac (15105248480718819881517320891358964677482729) (13351365802436380094642334457962438012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13351365802436380094642334457962438012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13351365802436380094642334457962438012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (15105248480718819881517320891358964677482729 : Int) * 3 ≤ (4 : Int) * 13351365802436380094642334457962438012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8089717767589060734017375157772858017551813 rfl
  have hBridge42 : (q11EdgeS003G029082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13351365802436380094642334457962438012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13351365802436380094642334457962438012499999 rfl
  have hInt45 : (2 : Int) * 13351365802436380094642334457962438012500000 ≤ (15105248480718819881517320891358964677482729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18613013837283699455267293758152018007448187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15105248480718819881517320891358964677482729 : Int) - (Nat.log2 6675682901218190047321167228981219006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G029082P05LogDown_exact : rdn (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK) = q11EdgeS003G029082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogArgument = N3.frac (15105248480718819881517320891358964677482729) (6675682901218190047321167228981219006250000) := rfl
  have hInt10 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13351365802436380094642334457962438012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15105248480718819881517320891358964677482729 : Int) * 1 * (13351365802436380094642334457962438012500000 : Int) = (15105248480718819881517320891358964677482729 : Int) * 6675682901218190047321167228981219006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK) = N3.frac (15105248480718819881517320891358964677482729) (13351365802436380094642334457962438012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13351365802436380094642334457962438012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1243947367689 : Int) * 13351365802436380094642334457962438012500000 ≤ (15105248480718819881517320891358964677482729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2432356864652309072311113182914338804180704 rfl
  have hInt18 : (15105248480718819881517320891358964677482729 : Int) * 1099511627776 < ((1243947367689 : Int)+1) * 13351365802436380094642334457962438012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10919008937784071022331221275048099208319295 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK)) = N3.frac (1243947367689) 1099511627776 := root129_rdn_cert (1243947367689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P05LogDown = N3.frac (1243947367689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1243947367689 : Int) * 1099511627776 = (1243947367689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK)) = q11EdgeS003G029082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P05LogUp_exact : rup (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK) = q11EdgeS003G029082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogArgument = N3.frac (15105248480718819881517320891358964677482729) (6675682901218190047321167228981219006250000) := rfl
  have hInt10 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13351365802436380094642334457962438012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15105248480718819881517320891358964677482729 : Int) * 1 * (13351365802436380094642334457962438012500000 : Int) = (15105248480718819881517320891358964677482729 : Int) * 6675682901218190047321167228981219006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK) = N3.frac (15105248480718819881517320891358964677482729) (13351365802436380094642334457962438012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13351365802436380094642334457962438012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1243947367690 : Int)-1) * 13351365802436380094642334457962438012500000 < (15105248480718819881517320891358964677482729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2432356864652309072311113182914338804180703 rfl
  have hInt18 : (15105248480718819881517320891358964677482729 : Int) * 1099511627776 ≤ (1243947367690 : Int) * 13351365802436380094642334457962438012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10919008937784071022331221275048099208319296 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK)) = N3.frac (1243947367690) 1099511627776 := root129_rup_cert (1243947367690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P05LogUp = N3.frac (621973683845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1243947367690 : Int) * 549755813888 = (621973683845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P05LogArgument / pow2z q11EdgeS003G029082P05LogK)) = q11EdgeS003G029082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P05LogY_exact : logCoordinate q11EdgeS003G029082P05LogDown = q11EdgeS003G029082P05LogY := by
  have hBridge1 : q11EdgeS003G029082P05LogDown = N3.frac (1243947367689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1243947367689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (144435739913 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P05LogDown - (1 : Rat)) = N3.frac (144435739913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1243947367689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2343458995465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P05LogDown + (1 : Rat)) = N3.frac (2343458995465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144435739913 : Int) * 1099511627776 * (2343458995465 : Int) = (144435739913 : Int) * 1099511627776 * (2343458995465 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P05LogDown - (1 : Rat)) / (q11EdgeS003G029082P05LogDown + (1 : Rat))) = N3.frac (144435739913) (2343458995465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P05LogDown = ((q11EdgeS003G029082P05LogDown - (1 : Rat)) / (q11EdgeS003G029082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P05LogDown = N3.frac (144435739913) (2343458995465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt23 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144435739913 : Int) * 2343458995465 = (144435739913 : Int) * 2343458995465 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P05LogDown = q11EdgeS003G029082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P05LogH0 : Rat := ((495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116 : Rat) / 494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875)
def q11EdgeS003G029082P05LogH1 : Rat := ((30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489 : Rat) / 90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875)
def q11EdgeS003G029082P05LogH2 : Rat := ((3288437754770679751857827813986758068261858564500577471524084913794661601056 : Rat) / 16397564500090186587694336522136340098551621927399339915324874908361241421875)
def q11EdgeS003G029082P05LogH3 : Rat := ((427810870673823971911594797791552988931248501488249 : Rat) / 2985826925727747709547811860545291326428209964311875)
def q11EdgeS003G029082P05LogH4 : Rat := ((60597555844362037827456596 : Rat) / 543688206279156862166056275)
def q11EdgeS003G029082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P05LogP1 : Rat := ((20861682964215781247569 : Rat) / 5491800063425826890566225)
def q11EdgeS003G029082P05LogP2 : Rat := ((435209816099450945248768308975834434068409761 : Rat) / 30159867936643916258058705662073649761901110750625)
def q11EdgeS003G029082P05LogP3 : Rat := ((9079209206381398831322141159685949039660961136481082138520477121009 : Rat) / 165631964647375622097922591132690304025773958862619595104291665741022640625)
def q11EdgeS003G029082P05LogP4 : Rat := ((189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121 : Rat) / 909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625)
def q11EdgeS003G029082P05LogP5 : Rat := ((3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849 : Rat) / 4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625)
def q11EdgeS003G029082P05LogP6 : Rat := ((82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081 : Rat) / 27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625)
theorem q11EdgeS003G029082P05LogH6_exact : hsum (q11EdgeS003G029082P05LogY ^ 2) 6 0 = q11EdgeS003G029082P05LogH6 := by
  have hBridge1 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt2 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge6 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge8 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P05LogH5_exact : hsum (q11EdgeS003G029082P05LogY ^ 2) 5 1 = q11EdgeS003G029082P05LogH5 := by
  have hBridge1 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt2 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge6 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge8 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20861682964215781247569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5491800063425826890566225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH6)) = q11EdgeS003G029082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 5 0 q11EdgeS003G029082P05LogH6 q11EdgeS003G029082P05LogH5 q11EdgeS003G029082P05LogH6_exact hBridge32
theorem q11EdgeS003G029082P05LogH4_exact : hsum (q11EdgeS003G029082P05LogY ^ 2) 4 2 = q11EdgeS003G029082P05LogH4 := by
  have hBridge1 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt2 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge6 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge8 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogH4 = N3.frac (60597555844362037827456596) (543688206279156862166056275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60409800697684095796228475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20861682964215781247569 : Int) * (1 : Int) * (60409800697684095796228475 : Int) = (20861682964215781247569 : Int) * 5491800063425826890566225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH5) = N3.frac (20861682964215781247569) (60409800697684095796228475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60409800697684095796228475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (543688206279156862166056275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60409800697684095796228475 + (20861682964215781247569 : Int) * 9) * (543688206279156862166056275 : Int) = (60597555844362037827456596 : Int) * 9 * 60409800697684095796228475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH5)) = N3.frac (60597555844362037827456596) (543688206279156862166056275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (543688206279156862166056275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (543688206279156862166056275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60597555844362037827456596 : Int) * 543688206279156862166056275 = (60597555844362037827456596 : Int) * 543688206279156862166056275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH5)) = q11EdgeS003G029082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 4 1 q11EdgeS003G029082P05LogH5 q11EdgeS003G029082P05LogH4 q11EdgeS003G029082P05LogH5_exact hBridge32
theorem q11EdgeS003G029082P05LogH3_exact : hsum (q11EdgeS003G029082P05LogY ^ 2) 3 3 = q11EdgeS003G029082P05LogH3 := by
  have hBridge1 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt2 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge6 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge8 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogH3 = N3.frac (427810870673823971911594797791552988931248501488249) (2985826925727747709547811860545291326428209964311875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P05LogH4 = N3.frac (60597555844362037827456596) (543688206279156862166056275) := rfl
  have hInt19 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (543688206279156862166056275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2985826925727747709547811860545291326428209964311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20861682964215781247569 : Int) * (60597555844362037827456596 : Int) * (2985826925727747709547811860545291326428209964311875 : Int) = (1264166998431441976193103427939942298647078015124 : Int) * 5491800063425826890566225 * 543688206279156862166056275 := rfl
  have hBridge23 : ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH4) = N3.frac (1264166998431441976193103427939942298647078015124) (2985826925727747709547811860545291326428209964311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2985826925727747709547811860545291326428209964311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2985826925727747709547811860545291326428209964311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2985826925727747709547811860545291326428209964311875 + (1264166998431441976193103427939942298647078015124 : Int) * 7) * (2985826925727747709547811860545291326428209964311875 : Int) = (427810870673823971911594797791552988931248501488249 : Int) * 7 * 2985826925727747709547811860545291326428209964311875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH4)) = N3.frac (427810870673823971911594797791552988931248501488249) (2985826925727747709547811860545291326428209964311875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2985826925727747709547811860545291326428209964311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2985826925727747709547811860545291326428209964311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (427810870673823971911594797791552988931248501488249 : Int) * 2985826925727747709547811860545291326428209964311875 = (427810870673823971911594797791552988931248501488249 : Int) * 2985826925727747709547811860545291326428209964311875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH4)) = q11EdgeS003G029082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 3 2 q11EdgeS003G029082P05LogH4 q11EdgeS003G029082P05LogH3 q11EdgeS003G029082P05LogH4_exact hBridge32
theorem q11EdgeS003G029082P05LogH2_exact : hsum (q11EdgeS003G029082P05LogY ^ 2) 2 4 = q11EdgeS003G029082P05LogH2 := by
  have hBridge1 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt2 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge6 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge8 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogH2 = N3.frac (3288437754770679751857827813986758068261858564500577471524084913794661601056) (16397564500090186587694336522136340098551621927399339915324874908361241421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P05LogH3 = N3.frac (427810870673823971911594797791552988931248501488249) (2985826925727747709547811860545291326428209964311875) := rfl
  have hInt19 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2985826925727747709547811860545291326428209964311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20861682964215781247569 : Int) * (427810870673823971911594797791552988931248501488249 : Int) * (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) = (8924854752642434318960509559490048551534179020709488459109932122413316681 : Int) * 5491800063425826890566225 * 2985826925727747709547811860545291326428209964311875 := rfl
  have hBridge23 : ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH3) = N3.frac (8924854752642434318960509559490048551534179020709488459109932122413316681) (16397564500090186587694336522136340098551621927399339915324874908361241421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16397564500090186587694336522136340098551621927399339915324874908361241421875 + (8924854752642434318960509559490048551534179020709488459109932122413316681 : Int) * 5) * (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) = (3288437754770679751857827813986758068261858564500577471524084913794661601056 : Int) * 5 * 16397564500090186587694336522136340098551621927399339915324874908361241421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH3)) = N3.frac (3288437754770679751857827813986758068261858564500577471524084913794661601056) (16397564500090186587694336522136340098551621927399339915324874908361241421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3288437754770679751857827813986758068261858564500577471524084913794661601056 : Int) * 16397564500090186587694336522136340098551621927399339915324874908361241421875 = (3288437754770679751857827813986758068261858564500577471524084913794661601056 : Int) * 16397564500090186587694336522136340098551621927399339915324874908361241421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH3)) = q11EdgeS003G029082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 2 3 q11EdgeS003G029082P05LogH3 q11EdgeS003G029082P05LogH2 q11EdgeS003G029082P05LogH3_exact hBridge32
theorem q11EdgeS003G029082P05LogH1_exact : hsum (q11EdgeS003G029082P05LogY ^ 2) 1 5 = q11EdgeS003G029082P05LogH1 := by
  have hBridge1 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt2 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge6 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge8 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogH1 = N3.frac (30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489) (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P05LogH2 = N3.frac (3288437754770679751857827813986758068261858564500577471524084913794661601056) (16397564500090186587694336522136340098551621927399339915324874908361241421875) := rfl
  have hInt19 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16397564500090186587694336522136340098551621927399339915324874908361241421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20861682964215781247569 : Int) * (3288437754770679751857827813986758068261858564500577471524084913794661601056 : Int) * (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) = (68602345887583482707309612415450961145468414629634512510282759424025903131424623508152042647832864 : Int) * 5491800063425826890566225 * 16397564500090186587694336522136340098551621927399339915324874908361241421875 := rfl
  have hBridge23 : ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH2) = N3.frac (68602345887583482707309612415450961145468414629634512510282759424025903131424623508152042647832864) (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 + (68602345887583482707309612415450961145468414629634512510282759424025903131424623508152042647832864 : Int) * 3) * (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) = (30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489 : Int) * 3 * 90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH2)) = N3.frac (30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489) (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489 : Int) * 90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 = (30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489 : Int) * 90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH2)) = q11EdgeS003G029082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 1 4 q11EdgeS003G029082P05LogH2 q11EdgeS003G029082P05LogH1 q11EdgeS003G029082P05LogH2_exact hBridge32
theorem q11EdgeS003G029082P05LogH0_exact : hsum (q11EdgeS003G029082P05LogY ^ 2) 0 6 = q11EdgeS003G029082P05LogH0 := by
  have hBridge1 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt2 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge6 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge8 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P05LogH0 = N3.frac (495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116) (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P05LogH1 = N3.frac (30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489) (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875) := rfl
  have hInt19 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20861682964215781247569 : Int) * (30085984266429041520011987002493021274567862770309319917591023265171602880742312724950836423598223489 : Int) * (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) = (627644265432626763812234098189499174087774506061094096255165867514203813623029261424545292520325981978810012212468499948241 : Int) * 5491800063425826890566225 * 90052145761624374111914032170232710940267183067039056215242221517242730932832664304328053142851171875 := rfl
  have hBridge23 : ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH1) = N3.frac (627644265432626763812234098189499174087774506061094096255165867514203813623029261424545292520325981978810012212468499948241) (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 + (627644265432626763812234098189499174087774506061094096255165867514203813623029261424545292520325981978810012212468499948241 : Int) * 1) * (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) = (495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116 : Int) * 1 * 494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH1)) = N3.frac (495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116) (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116 : Int) * 494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 = (495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116 : Int) * 494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P05LogY ^ 2) * q11EdgeS003G029082P05LogH1)) = q11EdgeS003G029082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 0 5 q11EdgeS003G029082P05LogH1 q11EdgeS003G029082P05LogH0 q11EdgeS003G029082P05LogH1_exact hBridge32
theorem q11EdgeS003G029082P05LogP0_exact : (q11EdgeS003G029082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P05LogP0 := by
  have hBridge1 : q11EdgeS003G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P05LogP1_exact : (q11EdgeS003G029082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P05LogP1 := by
  have hBridge1 : q11EdgeS003G029082P05LogP1 = N3.frac (20861682964215781247569) (5491800063425826890566225) := rfl
  have hBridge2 : q11EdgeS003G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt4 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge8 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge10 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20861682964215781247569 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 1 * 5491800063425826890566225 := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogP0 * (q11EdgeS003G029082P05LogY ^ 2)) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20861682964215781247569 : Int) * 5491800063425826890566225 = (20861682964215781247569 : Int) * 5491800063425826890566225 := rfl
  have hBridge19 : (q11EdgeS003G029082P05LogP0 * (q11EdgeS003G029082P05LogY ^ 2)) = q11EdgeS003G029082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 0 q11EdgeS003G029082P05LogP0 q11EdgeS003G029082P05LogP1 q11EdgeS003G029082P05LogP0_exact hBridge19
theorem q11EdgeS003G029082P05LogP2_exact : (q11EdgeS003G029082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P05LogP2 := by
  have hBridge1 : q11EdgeS003G029082P05LogP2 = N3.frac (435209816099450945248768308975834434068409761) (30159867936643916258058705662073649761901110750625) := rfl
  have hBridge2 : q11EdgeS003G029082P05LogP1 = N3.frac (20861682964215781247569) (5491800063425826890566225) := rfl
  have hBridge3 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt4 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge8 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge10 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge9.trans hBridge8
  have hInt11 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30159867936643916258058705662073649761901110750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20861682964215781247569 : Int) * (20861682964215781247569 : Int) * (30159867936643916258058705662073649761901110750625 : Int) = (435209816099450945248768308975834434068409761 : Int) * 5491800063425826890566225 * 5491800063425826890566225 := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogP1 * (q11EdgeS003G029082P05LogY ^ 2)) = N3.frac (435209816099450945248768308975834434068409761) (30159867936643916258058705662073649761901110750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30159867936643916258058705662073649761901110750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30159867936643916258058705662073649761901110750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435209816099450945248768308975834434068409761 : Int) * 30159867936643916258058705662073649761901110750625 = (435209816099450945248768308975834434068409761 : Int) * 30159867936643916258058705662073649761901110750625 := rfl
  have hBridge19 : (q11EdgeS003G029082P05LogP1 * (q11EdgeS003G029082P05LogY ^ 2)) = q11EdgeS003G029082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 1 q11EdgeS003G029082P05LogP1 q11EdgeS003G029082P05LogP2 q11EdgeS003G029082P05LogP1_exact hBridge19
theorem q11EdgeS003G029082P05LogP3_exact : (q11EdgeS003G029082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P05LogP3 := by
  have hBridge1 : q11EdgeS003G029082P05LogP3 = N3.frac (9079209206381398831322141159685949039660961136481082138520477121009) (165631964647375622097922591132690304025773958862619595104291665741022640625) := rfl
  have hBridge2 : q11EdgeS003G029082P05LogP2 = N3.frac (435209816099450945248768308975834434068409761) (30159867936643916258058705662073649761901110750625) := rfl
  have hBridge3 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt4 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge8 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge10 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge9.trans hBridge8
  have hInt11 : (30159867936643916258058705662073649761901110750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165631964647375622097922591132690304025773958862619595104291665741022640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (435209816099450945248768308975834434068409761 : Int) * (20861682964215781247569 : Int) * (165631964647375622097922591132690304025773958862619595104291665741022640625 : Int) = (9079209206381398831322141159685949039660961136481082138520477121009 : Int) * 30159867936643916258058705662073649761901110750625 * 5491800063425826890566225 := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogP2 * (q11EdgeS003G029082P05LogY ^ 2)) = N3.frac (9079209206381398831322141159685949039660961136481082138520477121009) (165631964647375622097922591132690304025773958862619595104291665741022640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165631964647375622097922591132690304025773958862619595104291665741022640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165631964647375622097922591132690304025773958862619595104291665741022640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9079209206381398831322141159685949039660961136481082138520477121009 : Int) * 165631964647375622097922591132690304025773958862619595104291665741022640625 = (9079209206381398831322141159685949039660961136481082138520477121009 : Int) * 165631964647375622097922591132690304025773958862619595104291665741022640625 := rfl
  have hBridge19 : (q11EdgeS003G029082P05LogP2 * (q11EdgeS003G029082P05LogY ^ 2)) = q11EdgeS003G029082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 2 q11EdgeS003G029082P05LogP2 q11EdgeS003G029082P05LogP3 q11EdgeS003G029082P05LogP2_exact hBridge19
theorem q11EdgeS003G029082P05LogP4_exact : (q11EdgeS003G029082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P05LogP4 := by
  have hBridge1 : q11EdgeS003G029082P05LogP4 = N3.frac (189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121) (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625) := rfl
  have hBridge2 : q11EdgeS003G029082P05LogP3 = N3.frac (9079209206381398831322141159685949039660961136481082138520477121009) (165631964647375622097922591132690304025773958862619595104291665741022640625) := rfl
  have hBridge3 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt4 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge8 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge10 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge9.trans hBridge8
  have hInt11 : (165631964647375622097922591132690304025773958862619595104291665741022640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9079209206381398831322141159685949039660961136481082138520477121009 : Int) * (20861682964215781247569 : Int) * (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 : Int) = (189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121 : Int) * 165631964647375622097922591132690304025773958862619595104291665741022640625 * 5491800063425826890566225 := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogP3 * (q11EdgeS003G029082P05LogY ^ 2)) = N3.frac (189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121) (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121 : Int) * 909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 = (189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121 : Int) * 909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 := rfl
  have hBridge19 : (q11EdgeS003G029082P05LogP3 * (q11EdgeS003G029082P05LogY ^ 2)) = q11EdgeS003G029082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 3 q11EdgeS003G029082P05LogP3 q11EdgeS003G029082P05LogP4 q11EdgeS003G029082P05LogP3_exact hBridge19
theorem q11EdgeS003G029082P05LogP5_exact : (q11EdgeS003G029082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P05LogP5 := by
  have hBridge1 : q11EdgeS003G029082P05LogP5 = N3.frac (3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849) (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625) := rfl
  have hBridge2 : q11EdgeS003G029082P05LogP4 = N3.frac (189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121) (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625) := rfl
  have hBridge3 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt4 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge8 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge10 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge9.trans hBridge8
  have hInt11 : (909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (189407584029317911175375550462881616884036591808811269812272837702922332815700443400077121 : Int) * (20861682964215781247569 : Int) * (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 : Int) = (3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849 : Int) * 909617633955801758706202345153865767073405889566051072881234560780229605382148124286141950937890625 * 5491800063425826890566225 := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogP4 * (q11EdgeS003G029082P05LogY ^ 2)) = N3.frac (3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849) (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849 : Int) * 4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 = (3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849 : Int) * 4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 := rfl
  have hBridge19 : (q11EdgeS003G029082P05LogP4 * (q11EdgeS003G029082P05LogY ^ 2)) = q11EdgeS003G029082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 4 q11EdgeS003G029082P05LogP4 q11EdgeS003G029082P05LogP5 q11EdgeS003G029082P05LogP4_exact hBridge19
theorem q11EdgeS003G029082P05LogP6_exact : (q11EdgeS003G029082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P05LogP6 := by
  have hBridge1 : q11EdgeS003G029082P05LogP6 = N3.frac (82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081) (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625) := rfl
  have hBridge2 : q11EdgeS003G029082P05LogP5 = N3.frac (3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849) (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625) := rfl
  have hBridge3 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hInt4 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge8 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge10 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge9.trans hBridge8
  have hInt11 : (4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3951360969037690548888273756139159404729461641608493322715051838553951024863384532978718781679321757360193768849 : Int) * (20861682964215781247569 : Int) * (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 : Int) = (82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081 : Int) * 4995438179851722686349838542759764183478270443898490800333115780176358997111884393553559101779258762202444649173713369140625 * 5491800063425826890566225 := rfl
  have hBridge15 : (q11EdgeS003G029082P05LogP5 * (q11EdgeS003G029082P05LogY ^ 2)) = N3.frac (82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081) (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081 : Int) * 27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 = (82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081 : Int) * 27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 := rfl
  have hBridge19 : (q11EdgeS003G029082P05LogP5 * (q11EdgeS003G029082P05LogY ^ 2)) = q11EdgeS003G029082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05LogY ^ 2) 5 q11EdgeS003G029082P05LogP5 q11EdgeS003G029082P05LogP6 q11EdgeS003G029082P05LogP5_exact hBridge19
def q11EdgeS003G029082P05LogPositive : QI := ⟨((897829043961 : Rat) / 1099511627776), ((897829043963 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P05LogPositive_exact : logPos q11EdgeS003G029082P05LogArgument q11EdgeS003G029082P05LogK = q11EdgeS003G029082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P05LogArgument q11EdgeS003G029082P05LogK q11EdgeS003G029082P05LogDown q11EdgeS003G029082P05LogUp q11EdgeS003G029082P05LogY q11EdgeS003G029082P05LogH0 q11EdgeS003G029082P05LogP6 q11EdgeS003G029082P05LogPositive
    q11EdgeS003G029082P05LogDown_exact q11EdgeS003G029082P05LogUp_exact q11EdgeS003G029082P05LogY_exact q11EdgeS003G029082P05LogH0_exact q11EdgeS003G029082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P05LogDown = N3.frac (1243947367689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P05LogUp = N3.frac (621973683845) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082P05LogY = N3.frac (144435739913) (2343458995465) := rfl
  have hBridge7 : q11EdgeS003G029082P05LogH0 = N3.frac (495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116) (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875) := rfl
  have hBridge8 : q11EdgeS003G029082P05LogP6 = N3.frac (82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081) (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1243947367689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1243947367688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2343458995465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343458995464 rfl
  have hInt15 : (0 : Int) * 2343458995465 ≤ (144435739913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144435739913 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G029082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144435739913 : Int) * (495176024070753172712446249831406153338436548452011683329233628104973744527699584223226896368666943440020830280410092044870116 : Int) * (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 : Int) = (71521115423836732763914455278641199262658217978268182254978506258583354826296524171064238137490982805223530157683626913573250400442139908 : Int) * 2343458995465 * 494548379805320545948634015733216654164348773945950589232978462237459540714076554961802351076146617458042020268197623544921875 := rfl
  have hBridge21 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0) = N3.frac (71521115423836732763914455278641199262658217978268182254978506258583354826296524171064238137490982805223530157683626913573250400442139908) (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (71521115423836732763914455278641199262658217978268182254978506258583354826296524171064238137490982805223530157683626913573250400442139908 : Int) * (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 : Int) = (143042230847673465527828910557282398525316435956536364509957012517166709652593048342128476274981965610447060315367253827146500800884279816 : Int) * 1 * 1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) = N3.frac (143042230847673465527828910557282398525316435956536364509957012517166709652593048342128476274981965610447060315367253827146500800884279816) (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (64290331549027941055244280272381239343848069694622380565194952598206781528621815984252721499590214120296533091162603223014533841035234672124161810788443603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144435739913 : Int) * (82432039813240749997140715405838264264019500446762861340148362615779698502300488264082381034620268379033671749029085307977817229178081 : Int) * (64290331549027941055244280272381239343848069694622380565194952598206781528621815984252721499590214120296533091162603223014533841035234672124161810788443603515625 : Int) = (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953 : Int) * 2343458995465 * 27433947712949487886696634265225240013435068911190858503368523157854707101550704616460184255511681543838406770705089326573289286070335168847900390625 := rfl
  have hBridge31 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) = N3.frac (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953) (64290331549027941055244280272381239343848069694622380565194952598206781528621815984252721499590214120296533091162603223014533841035234672124161810788443603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2343458995465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (144435739913 : Int) * (144435739913 : Int) * (5491800063425826890566225 : Int) = (20861682964215781247569 : Int) * 2343458995465 * 2343458995465 := rfl
  have hBridge36 : (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) = N3.frac (20861682964215781247569) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G029082P05LogY ^ 2) = (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogY) := pow_two q11EdgeS003G029082P05LogY
  have hBridge38 : (q11EdgeS003G029082P05LogY ^ 2) = N3.frac (20861682964215781247569) (5491800063425826890566225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5491800063425826890566225 - (20861682964215781247569 : Int) * 1) * (5491800063425826890566225 : Int) = (5470938380461611109318656 : Int) * 1 * 5491800063425826890566225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2)) = N3.frac (5470938380461611109318656) (5491800063425826890566225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (64290331549027941055244280272381239343848069694622380565194952598206781528621815984252721499590214120296533091162603223014533841035234672124161810788443603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5491800063425826890566225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (64046112076550735295388530880979178292095331543945833481332495038076381520243192271742080685682261838114544658038481724038838827745862129489155614310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5470938380461611109318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953 : Int) * 5491800063425826890566225 * (64046112076550735295388530880979178292095331543945833481332495038076381520243192271742080685682261838114544658038481724038838827745862129489155614310400000000000 : Int) = (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953 : Int) * 64290331549027941055244280272381239343848069694622380565194952598206781528621815984252721499590214120296533091162603223014533841035234672124161810788443603515625 * (5470938380461611109318656 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))) = N3.frac (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953) (64046112076550735295388530880979178292095331543945833481332495038076381520243192271742080685682261838114544658038481724038838827745862129489155614310400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (64046112076550735295388530880979178292095331543945833481332495038076381520243192271742080685682261838114544658038481724038838827745862129489155614310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953 : Int) * (32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 : Int) = (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953 : Int) * 1 * 64046112076550735295388530880979178292095331543945833481332495038076381520243192271742080685682261838114544658038481724038838827745862129489155614310400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2)))) = N3.frac (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953) (32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G029082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G029082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G029082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((621973683845 : Int) * 1099511627776 - (1243947367689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G029082P05LogUp - q11EdgeS003G029082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1243947367689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1243947367689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1243947367689 : Int) = (1 : Int) * 1099511627776 * (1243947367689 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G029082P05LogUp - q11EdgeS003G029082P05LogDown) / q11EdgeS003G029082P05LogDown) = N3.frac (1) (1243947367689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1056760849263087132373910759536156441819572970475106252441986168128260295084012672483744331313757320328889986857634948446640840657806725136571067636121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((143042230847673465527828910557282398525316435956536364509957012517166709652593048342128476274981965610447060315367253827146500800884279816 : Int) * 32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 - (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953 : Int) * 1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875) * (1056760849263087132373910759536156441819572970475106252441986168128260295084012672483744331313757320328889986857634948446640840657806725136571067636121600000000000 : Int) = (130429205128564036951758116952131024108704133401779872455246822729801755752124396159132009491257065102968801013800666273549148489292031852627813866107247646091767 : Int) * 1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 * 32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) = N3.frac (130429205128564036951758116952131024108704133401779872455246822729801755752124396159132009491257065102968801013800666273549148489292031852627813866107247646091767) (1056760849263087132373910759536156441819572970475106252441986168128260295084012672483744331313757320328889986857634948446640840657806725136571067636121600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G029082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1056760849263087132373910759536156441819572970475106252441986168128260295084012672483744331313757320328889986857634948446640840657806725136571067636121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((130429205128564036951758116952131024108704133401779872455246822729801755752124396159132009491257065102968801013800666273549148489292031852627813866107247646091767 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1056760849263087132373910759536156441819572970475106252441986168128260295084012672483744331313757320328889986857634948446640840657806725136571067636121600000000000) * (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 : Int) = (8426953206263732827845821154980631521304627040082046650149129148305571429201059939924181528185868636655245827879067189003272386727219310571110788973192957745096787869503 : Int) * 1056760849263087132373910759536156441819572970475106252441986168128260295084012672483744331313757320328889986857634948446640840657806725136571067636121600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) + ((q11EdgeS003G029082P05LogK : Rat) * L2.lo)) = N3.frac (8426953206263732827845821154980631521304627040082046650149129148305571429201059939924181528185868636655245827879067189003272386727219310571110788973192957745096787869503) (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((143042230847673465527828910557282398525316435956536364509957012517166709652593048342128476274981965610447060315367253827146500800884279816 : Int) * 32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 + (11906132662963302060240071864020407778981282930488827943313351527605568882583828955083911646722176932312365515012180775815373513287015622076446953 : Int) * 1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875) * (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 : Int) = (26085841025712964551302774506013399990689431749738657043984046998489202886665043625335652004793620128227496935495639777934627858644647133455938161827660938318133 : Int) * 1158953849347419778871111245999092905801193086807281732048440551964977371575390112275893199098781813871280784603469572758682849489404296875 * 32023056038275367647694265440489589146047665771972916740666247519038190760121596135871040342841130919057272329019240862019419413872931064744577807155200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) = N3.frac (26085841025712964551302774506013399990689431749738657043984046998489202886665043625335652004793620128227496935495639777934627858644647133455938161827660938318133) (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1243947367689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((26085841025712964551302774506013399990689431749738657043984046998489202886665043625335652004793620128227496935495639777934627858644647133455938161827660938318133 : Int) * 1243947367689 + (1 : Int) * 211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000) * (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 : Int) = (26085841025882868982424540185535020457061490710842246863226493986224457491754827650024167094907044492406887555280743483483602694463472019679915352350540938318133 : Int) * 211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 * 1243947367689 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) + ((q11EdgeS003G029082P05LogUp - q11EdgeS003G029082P05LogDown) / q11EdgeS003G029082P05LogDown)) = N3.frac (26085841025882868982424540185535020457061490710842246863226493986224457491754827650024167094907044492406887555280743483483602694463472019679915352350540938318133) (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G029082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((26085841025882868982424540185535020457061490710842246863226493986224457491754827650024167094907044492406887555280743483483602694463472019679915352350540938318133 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000) * (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 : Int) = (8426953206272036616531576475535388995025107810706729446073984814045763206145315098704621823872999203369595252624348521661453587604982623014649887960529518005208790483137 : Int) * 211352169852617426474782151907231288363914594095021250488397233625652059016802534496748866262751464065777997371526989689328168131561345027314213527224320000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) + ((q11EdgeS003G029082P05LogUp - q11EdgeS003G029082P05LogDown) / q11EdgeS003G029082P05LogDown)) + ((q11EdgeS003G029082P05LogK : Rat) * L2.hi)) = N3.frac (8426953206272036616531576475535388995025107810706729446073984814045763206145315098704621823872999203369595252624348521661453587604982623014649887960529518005208790483137) (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (897829043961 : Int) * 10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 ≤ (8426953206263732827845821154980631521304627040082046650149129148305571429201059939924181528185868636655245827879067189003272386727219310571110788973192957745096787869503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6414947547267905356908834802665081456845063392377188602094956309808986624245817929921566570364781466368539222020551833892341017769335777787306165427355713066214598115328 rfl
  have hInt114 : (8426953206263732827845821154980631521304627040082046650149129148305571429201059939924181528185868636655245827879067189003272386727219310571110788973192957745096787869503 : Int) * 1099511627776 < ((897829043961 : Int)+1) * 10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3904982621316929920180137458430196295299203897418770894408814863318555319933993324802499165121129864968277055886039459531885941779558022374520666956644286933785401884671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) + ((q11EdgeS003G029082P05LogK : Rat) * L2.lo))) = N3.frac (897829043961) 1099511627776 := root129_rdn_cert (897829043961 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((897829043963 : Int)-1) * 10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 < (8426953206272036616531576475535388995025107810706729446073984814045763206145315098704621823872999203369595252624348521661453587604982623014649887960529518005208790483137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5225129593265834327033923812877158643552661413582101521445601711069341522633255176137182657618570153565215190177321721140093725069792799492293915395817670858100348813311 rfl
  have hInt118 : (8426953206272036616531576475535388995025107810706729446073984814045763206145315098704621823872999203369595252624348521661453587604982623014649887960529518005208790483137 : Int) * 1099511627776 ≤ (897829043963 : Int) * 10319930168584835277088972261095277752144267289795959496503771173127541944179811254724065735485911331336816277906591293424226959548893800161826832384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5094800575319000950055048448218119108591605876213857975058169462058200421546556078586883077867341177771601087729269572284133234479101000669532916988182329141899651186688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) + ((q11EdgeS003G029082P05LogUp - q11EdgeS003G029082P05LogDown) / q11EdgeS003G029082P05LogDown)) + ((q11EdgeS003G029082P05LogK : Rat) * L2.hi))) = N3.frac (897829043963) 1099511627776 := root129_rup_cert (897829043963 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G029082P05LogPositive.lo = N3.frac (897829043961) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G029082P05LogPositive.hi = N3.frac (897829043963) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (897829043961 : Int) * 1099511627776 = (897829043961 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) + ((q11EdgeS003G029082P05LogK : Rat) * L2.lo))) = q11EdgeS003G029082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (897829043963 : Int) * 1099511627776 = (897829043963 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P05LogY * q11EdgeS003G029082P05LogP6) / ((1 : Rat) - (q11EdgeS003G029082P05LogY ^ 2))))) + ((q11EdgeS003G029082P05LogUp - q11EdgeS003G029082P05LogDown) / q11EdgeS003G029082P05LogDown)) + ((q11EdgeS003G029082P05LogK : Rat) * L2.hi))) = q11EdgeS003G029082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G029082P05LogValue : QI := ⟨((897829043961 : Rat) / 1099511627776), ((897829043963 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P05LogValue_exact : logI q11EdgeS003G029082P05LogArgument = q11EdgeS003G029082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P05LogArgument q11EdgeS003G029082P05LogK q11EdgeS003G029082P05LogPositive q11EdgeS003G029082P05LogValue q11EdgeS003G029082P05LogK_exact q11EdgeS003G029082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P05LogArgument = N3.frac (15105248480718819881517320891358964677482729) (6675682901218190047321167228981219006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6675682901218190047321167228981219006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6675682901218190047321167228981219006249999 rfl
  have hInt7 : (0 : Int) * 6675682901218190047321167228981219006250000 < (15105248480718819881517320891358964677482729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15105248480718819881517320891358964677482728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P05LogPositive.lo = N3.frac (897829043961) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G029082P05LogPositive.hi = N3.frac (897829043963) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G029082P05LogValue.lo = N3.frac (897829043961) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G029082P05LogValue.hi = N3.frac (897829043963) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (897829043961 : Int) * 1099511627776 = (897829043961 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G029082P05LogPositive.lo = q11EdgeS003G029082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (897829043963 : Int) * 1099511627776 = (897829043963 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G029082P05LogPositive.hi = q11EdgeS003G029082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P05AtanMagnitude : Rat := ((3742655601944656239277 : Rat) / 1047748789525000000000)
def q11EdgeS003G029082P05AtanReduced : Rat := ((1047748789525000000000 : Rat) / 3742655601944656239277)
def q11EdgeS003G029082P05AtanRatio : Rat := ((448339556155343760723 : Rat) / 16018371197303624957108)
def q11EdgeS003G029082P05AtanDown : Rat := ((1923395289 : Rat) / 68719476736)
def q11EdgeS003G029082P05AtanUp : Rat := ((30774324625 : Rat) / 1099511627776)
def q11EdgeS003G029082P05AtanIndex : Nat := 1
theorem q11EdgeS003G029082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P05AtanArgument = q11EdgeS003G029082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P05AtanArgument = N3.frac (3742655601944656239277) (1047748789525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt5 : (0 : Int) * 1047748789525000000000 ≤ (3742655601944656239277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3742655601944656239277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P05AtanMagnitude = N3.frac (3742655601944656239277) (1047748789525000000000) := rfl
  have hInt8 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3742655601944656239277 : Int) * 1047748789525000000000 = (3742655601944656239277 : Int) * 1047748789525000000000 := rfl
  have hBridge11 : q11EdgeS003G029082P05AtanArgument = q11EdgeS003G029082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P05AtanMagnitude = q11EdgeS003G029082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P05AtanMagnitude = N3.frac (3742655601944656239277) (1047748789525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt5 : (1 : Int) * 1047748789525000000000 < (3742655601944656239277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694906812419656239276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1047748789525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1047748789525000000000 * (3742655601944656239277 : Int) = (1047748789525000000000 : Int) * 1 * (3742655601944656239277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P05AtanMagnitude) = N3.frac (1047748789525000000000) (3742655601944656239277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P05AtanReduced = N3.frac (1047748789525000000000) (3742655601944656239277) := rfl
  have hInt14 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047748789525000000000 : Int) * 3742655601944656239277 = (1047748789525000000000 : Int) * 3742655601944656239277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P05AtanMagnitude) = q11EdgeS003G029082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P05AtanIndex_exact : atIdx q11EdgeS003G029082P05AtanReduced = q11EdgeS003G029082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P05AtanReduced = N3.frac (1047748789525000000000) (3742655601944656239277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3742655601944656239277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3742655601944656239276 rfl
  have hInt12 : (1 : Int) * 3742655601944656239277 ≤ (1047748789525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4639334714255343760723 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3742655601944656239277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3742655601944656239276 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1047748789525000000000 : Int) * 8 < (3 : Int) * 3742655601944656239277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2845976489633968717830 rfl
  have hBridge25 : q11EdgeS003G029082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P05AtanIndex]
theorem q11EdgeS003G029082P05AtanRatio_exact : (q11EdgeS003G029082P05AtanReduced - (q11EdgeS003G029082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P05AtanReduced * ((q11EdgeS003G029082P05AtanIndex : Rat) / 4)) = q11EdgeS003G029082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P05AtanReduced = N3.frac (1047748789525000000000) (3742655601944656239277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14970622407778624957108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1047748789525000000000 : Int) * 4 - (1 : Int) * 3742655601944656239277) * (14970622407778624957108 : Int) = (448339556155343760723 : Int) * 3742655601944656239277 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P05AtanReduced - ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (448339556155343760723) (14970622407778624957108) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1047748789525000000000 : Int) * (1 : Int) * (3742655601944656239277 : Int) = (261937197381250000000 : Int) * 3742655601944656239277 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P05AtanReduced * ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (261937197381250000000) (3742655601944656239277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3742655601944656239277 + (261937197381250000000 : Int) * 1) * (3742655601944656239277 : Int) = (4004592799325906239277 : Int) * 1 * 3742655601944656239277 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P05AtanReduced * ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4004592799325906239277) (3742655601944656239277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14970622407778624957108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3742655601944656239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16018371197303624957108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4004592799325906239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (448339556155343760723 : Int) * 3742655601944656239277 * (16018371197303624957108 : Int) = (448339556155343760723 : Int) * 14970622407778624957108 * (4004592799325906239277 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P05AtanReduced - ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P05AtanReduced * ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (448339556155343760723) (16018371197303624957108) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P05AtanRatio = N3.frac (448339556155343760723) (16018371197303624957108) := rfl
  have hInt35 : (16018371197303624957108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16018371197303624957108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (448339556155343760723 : Int) * 16018371197303624957108 = (448339556155343760723 : Int) * 16018371197303624957108 := rfl
  have hBridge38 : ((q11EdgeS003G029082P05AtanReduced - ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P05AtanReduced * ((q11EdgeS003G029082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P05AtanDown_exact : rdn q11EdgeS003G029082P05AtanRatio = q11EdgeS003G029082P05AtanDown := by
  have hBridge1 : q11EdgeS003G029082P05AtanRatio = N3.frac (448339556155343760723) (16018371197303624957108) := rfl
  have hInt2 : 0 < (16018371197303624957108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30774324624 : Int) * 16018371197303624957108 ≤ (448339556155343760723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11178070751401516414656 rfl
  have hInt4 : (448339556155343760723 : Int) * 1099511627776 < ((30774324624 : Int)+1) * 16018371197303624957108 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4840300445902108542451 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P05AtanRatio) = N3.frac (30774324624) 1099511627776 := root129_rdn_cert (30774324624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30774324624 : Int) * 68719476736 = (1923395289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P05AtanRatio) = q11EdgeS003G029082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P05AtanUp_exact : rup q11EdgeS003G029082P05AtanRatio = q11EdgeS003G029082P05AtanUp := by
  have hBridge1 : q11EdgeS003G029082P05AtanRatio = N3.frac (448339556155343760723) (16018371197303624957108) := rfl
  have hInt2 : 0 < (16018371197303624957108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30774324625 : Int)-1) * 16018371197303624957108 < (448339556155343760723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11178070751401516414655 rfl
  have hInt4 : (448339556155343760723 : Int) * 1099511627776 ≤ (30774324625 : Int) * 16018371197303624957108 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4840300445902108542452 rfl
  have hBridge5 : (rup q11EdgeS003G029082P05AtanRatio) = N3.frac (30774324625) 1099511627776 := root129_rup_cert (30774324625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P05AtanUp = N3.frac (30774324625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30774324625 : Int) * 1099511627776 = (30774324625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P05AtanRatio) = q11EdgeS003G029082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P05AtanH0 : Rat := ((903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717 : Rat) / (385 * 2 ^ 360))
def q11EdgeS003G029082P05AtanH1 : Rat := ((191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS003G029082P05AtanH2 : Rat := ((8104511695072126506078639530349855917617816818215607011965617273197 : Rat) / (385 * 2 ^ 216))
def q11EdgeS003G029082P05AtanH3 : Rat := ((245158826094841910383020510847420464204504615 : Rat) / (77 * 2 ^ 144))
def q11EdgeS003G029082P05AtanH4 : Rat := ((51912736266626370808967 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G029082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P05AtanP1 : Rat := ((3699449437747393521 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G029082P05AtanP2 : Rat := ((13685926142449506050520392429232777441 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G029082P05AtanP3 : Rat := ((50630391772737179487277043221153500826039779577238359761 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G029082P05AtanP4 : Rat := ((187304574376582817379810478592125949156998994160468827376930973715038508481 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G029082P05AtanP5 : Rat := ((692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G029082P05AtanP6 : Rat := ((2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G029082P05AtanH6_exact : hsum (-q11EdgeS003G029082P05AtanDown ^ 2) 6 0 = q11EdgeS003G029082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge8 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (-3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P05AtanH5_exact : hsum (-q11EdgeS003G029082P05AtanDown ^ 2) 5 1 = q11EdgeS003G029082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge8 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (-3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3699449437747393521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH6)) = q11EdgeS003G029082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P05AtanDown ^ 2) 5 0 q11EdgeS003G029082P05AtanH6 q11EdgeS003G029082P05AtanH5 q11EdgeS003G029082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c76ea77e076afed8 : q11EdgeS003G029082P05AtanH4 = N3.frac (51912736266626370808967) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanH4_exact : hsum (-q11EdgeS003G029082P05AtanDown ^ 2) 4 2 = q11EdgeS003G029082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge8 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (-3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P05AtanH4 = N3.frac (51912736266626370808967) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c76ea77e076afed8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3699449437747393521 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-3699449437747393521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH5) = N3.frac (-3699449437747393521) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-3699449437747393521 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51912736266626370808967 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH5)) = N3.frac (51912736266626370808967) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51912736266626370808967 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51912736266626370808967 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH5)) = q11EdgeS003G029082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P05AtanDown ^ 2) 4 1 q11EdgeS003G029082P05AtanH5 q11EdgeS003G029082P05AtanH4 q11EdgeS003G029082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0fdc3539345a966 : q11EdgeS003G029082P05AtanH3 = N3.frac (245158826094841910383020510847420464204504615) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanH3_exact : hsum (-q11EdgeS003G029082P05AtanDown ^ 2) 3 3 = q11EdgeS003G029082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge8 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (-3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P05AtanH3 = N3.frac (245158826094841910383020510847420464204504615) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f0fdc3539345a966
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P05AtanH4 = N3.frac (51912736266626370808967) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c76ea77e076afed8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3699449437747393521 : Int) * (51912736266626370808967 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-21338726999277739124627164530216051611423 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH4) = N3.frac (-21338726999277739124627164530216051611423) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-21338726999277739124627164530216051611423 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245158826094841910383020510847420464204504615 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH4)) = N3.frac (245158826094841910383020510847420464204504615) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245158826094841910383020510847420464204504615 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245158826094841910383020510847420464204504615 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH4)) = q11EdgeS003G029082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P05AtanDown ^ 2) 3 2 q11EdgeS003G029082P05AtanH4 q11EdgeS003G029082P05AtanH3 q11EdgeS003G029082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e98405da4eec0f35 : q11EdgeS003G029082P05AtanH2 = N3.frac (8104511695072126506078639530349855917617816818215607011965617273197) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanH2_exact : hsum (-q11EdgeS003G029082P05AtanDown ^ 2) 2 4 = q11EdgeS003G029082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge8 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (-3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P05AtanH2 = N3.frac (8104511695072126506078639530349855917617816818215607011965617273197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e98405da4eec0f35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P05AtanH3 = N3.frac (245158826094841910383020510847420464204504615) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f0fdc3539345a966
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3699449437747393521 : Int) * (245158826094841910383020510847420464204504615 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-906952681355373932209720258553474187421105525334910923265599415 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH3) = N3.frac (-906952681355373932209720258553474187421105525334910923265599415) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-906952681355373932209720258553474187421105525334910923265599415 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8104511695072126506078639530349855917617816818215607011965617273197 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH3)) = N3.frac (8104511695072126506078639530349855917617816818215607011965617273197) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8104511695072126506078639530349855917617816818215607011965617273197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8104511695072126506078639530349855917617816818215607011965617273197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH3)) = q11EdgeS003G029082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P05AtanDown ^ 2) 2 3 q11EdgeS003G029082P05AtanH3 q11EdgeS003G029082P05AtanH2 q11EdgeS003G029082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6eb354b19612cf6a : q11EdgeS003G029082P05AtanH1 = N3.frac (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanH1_exact : hsum (-q11EdgeS003G029082P05AtanDown ^ 2) 1 5 = q11EdgeS003G029082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge8 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (-3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P05AtanH1 = N3.frac (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6eb354b19612cf6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P05AtanH2 = N3.frac (8104511695072126506078639530349855917617816818215607011965617273197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e98405da4eec0f35
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3699449437747393521 : Int) * (8104511695072126506078639530349855917617816818215607011965617273197 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-29982231233551753609071035066614261188940315985427924749128634546511388664842124756637 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH2) = N3.frac (-29982231233551753609071035066614261188940315985427924749128634546511388664842124756637) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-29982231233551753609071035066614261188940315985427924749128634546511388664842124756637 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH2)) = N3.frac (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH2)) = q11EdgeS003G029082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P05AtanDown ^ 2) 1 4 q11EdgeS003G029082P05AtanH2 q11EdgeS003G029082P05AtanH1 q11EdgeS003G029082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ebb29d07b3f810d : q11EdgeS003G029082P05AtanH0 = N3.frac (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanH0_exact : hsum (-q11EdgeS003G029082P05AtanDown ^ 2) 0 6 = q11EdgeS003G029082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge8 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (-3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P05AtanH0 = N3.frac (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3ebb29d07b3f810d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P05AtanH1 = N3.frac (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6eb354b19612cf6a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3699449437747393521 : Int) * (191379499324067201968994952431326180655108797109022587440331245200226872183830823205956649 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-235999593723599362907131791449378896838926305166008229745267902881682600443085270470937712804561687023157043 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH1) = N3.frac (-235999593723599362907131791449378896838926305166008229745267902881682600443085270470937712804561687023157043) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-235999593723599362907131791449378896838926305166008229745267902881682600443085270470937712804561687023157043 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH1)) = N3.frac (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P05AtanDown ^ 2)) * q11EdgeS003G029082P05AtanH1)) = q11EdgeS003G029082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P05AtanDown ^ 2) 0 5 q11EdgeS003G029082P05AtanH1 q11EdgeS003G029082P05AtanH0 q11EdgeS003G029082P05AtanH1_exact hBridge33
theorem q11EdgeS003G029082P05AtanP0_exact : (q11EdgeS003G029082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_94b20b7a3578c533 : q11EdgeS003G029082P05AtanP1 = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanP1_exact : (q11EdgeS003G029082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P05AtanP1 = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_94b20b7a3578c533
  have hBridge2 : q11EdgeS003G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge10 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3699449437747393521 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05AtanP0 * (q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3699449437747393521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (3699449437747393521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P05AtanP0 * (q11EdgeS003G029082P05AtanDown ^ 2)) = q11EdgeS003G029082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05AtanDown ^ 2) 0 q11EdgeS003G029082P05AtanP0 q11EdgeS003G029082P05AtanP1 q11EdgeS003G029082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a02dba324846b9b : q11EdgeS003G029082P05AtanP2 = N3.frac (13685926142449506050520392429232777441) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanP2_exact : (q11EdgeS003G029082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P05AtanP2 = N3.frac (13685926142449506050520392429232777441) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9a02dba324846b9b
  have hBridge2 : q11EdgeS003G029082P05AtanP1 = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_94b20b7a3578c533
  have hBridge3 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge10 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3699449437747393521 : Int) * (3699449437747393521 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (13685926142449506050520392429232777441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05AtanP1 * (q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (13685926142449506050520392429232777441) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13685926142449506050520392429232777441 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (13685926142449506050520392429232777441 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P05AtanP1 * (q11EdgeS003G029082P05AtanDown ^ 2)) = q11EdgeS003G029082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05AtanDown ^ 2) 1 q11EdgeS003G029082P05AtanP1 q11EdgeS003G029082P05AtanP2 q11EdgeS003G029082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fcb97242a1e54638 : q11EdgeS003G029082P05AtanP3 = N3.frac (50630391772737179487277043221153500826039779577238359761) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanP3_exact : (q11EdgeS003G029082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P05AtanP3 = N3.frac (50630391772737179487277043221153500826039779577238359761) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fcb97242a1e54638
  have hBridge2 : q11EdgeS003G029082P05AtanP2 = N3.frac (13685926142449506050520392429232777441) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9a02dba324846b9b
  have hBridge3 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge10 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13685926142449506050520392429232777441 : Int) * (3699449437747393521 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (50630391772737179487277043221153500826039779577238359761 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05AtanP2 * (q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (50630391772737179487277043221153500826039779577238359761) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50630391772737179487277043221153500826039779577238359761 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (50630391772737179487277043221153500826039779577238359761 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P05AtanP2 * (q11EdgeS003G029082P05AtanDown ^ 2)) = q11EdgeS003G029082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05AtanDown ^ 2) 2 q11EdgeS003G029082P05AtanP2 q11EdgeS003G029082P05AtanP3 q11EdgeS003G029082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b766493f0b814a90 : q11EdgeS003G029082P05AtanP4 = N3.frac (187304574376582817379810478592125949156998994160468827376930973715038508481) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanP4_exact : (q11EdgeS003G029082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P05AtanP4 = N3.frac (187304574376582817379810478592125949156998994160468827376930973715038508481) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b766493f0b814a90
  have hBridge2 : q11EdgeS003G029082P05AtanP3 = N3.frac (50630391772737179487277043221153500826039779577238359761) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fcb97242a1e54638
  have hBridge3 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge10 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50630391772737179487277043221153500826039779577238359761 : Int) * (3699449437747393521 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (187304574376582817379810478592125949156998994160468827376930973715038508481 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05AtanP3 * (q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (187304574376582817379810478592125949156998994160468827376930973715038508481) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187304574376582817379810478592125949156998994160468827376930973715038508481 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (187304574376582817379810478592125949156998994160468827376930973715038508481 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P05AtanP3 * (q11EdgeS003G029082P05AtanDown ^ 2)) = q11EdgeS003G029082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05AtanDown ^ 2) 3 q11EdgeS003G029082P05AtanP3 q11EdgeS003G029082P05AtanP4 q11EdgeS003G029082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_675ac0869083e96a : q11EdgeS003G029082P05AtanP5 = N3.frac (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanP5_exact : (q11EdgeS003G029082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P05AtanP5 = N3.frac (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_675ac0869083e96a
  have hBridge2 : q11EdgeS003G029082P05AtanP4 = N3.frac (187304574376582817379810478592125949156998994160468827376930973715038508481) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b766493f0b814a90
  have hBridge3 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge10 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (187304574376582817379810478592125949156998994160468827376930973715038508481 : Int) * (3699449437747393521 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05AtanP4 * (q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P05AtanP4 * (q11EdgeS003G029082P05AtanDown ^ 2)) = q11EdgeS003G029082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05AtanDown ^ 2) 4 q11EdgeS003G029082P05AtanP4 q11EdgeS003G029082P05AtanP5 q11EdgeS003G029082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b98005a699efb9d : q11EdgeS003G029082P05AtanP6 = N3.frac (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanP6_exact : (q11EdgeS003G029082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P05AtanP6 = N3.frac (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_3b98005a699efb9d
  have hBridge2 : q11EdgeS003G029082P05AtanP5 = N3.frac (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_675ac0869083e96a
  have hBridge3 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1923395289 : Int) * (1923395289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3699449437747393521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P05AtanDown ^ 2) = (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanDown) := pow_two q11EdgeS003G029082P05AtanDown
  have hBridge10 : (q11EdgeS003G029082P05AtanDown ^ 2) = N3.frac (3699449437747393521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (692923802364964155082334302023937443149614689572429151134688713401946643252196256701202951601 : Int) * (3699449437747393521 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P05AtanP5 * (q11EdgeS003G029082P05AtanDown ^ 2)) = N3.frac (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P05AtanP5 * (q11EdgeS003G029082P05AtanDown ^ 2)) = q11EdgeS003G029082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P05AtanDown ^ 2) 5 q11EdgeS003G029082P05AtanP5 q11EdgeS003G029082P05AtanP6 q11EdgeS003G029082P05AtanP5_exact hBridge19
def q11EdgeS003G029082P05AtanSeries : QI := ⟨((106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159 : Rat) / (5005 * 2 ^ 468)), ((106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS003G029082P05AtanShifted : QI := ⟨((99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791 : Rat) / (477313995361328125 * 2 ^ 468)), ((99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS003G029082P05AtanPositive : QI := ⟨((472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743 : Rat) / (477313995361328125 * 2 ^ 468)), ((472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS003G029082P05AtanValue : QI := ⟨((1426985645201 : Rat) / 1099511627776), ((1426985645203 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_52dbeb2b37b2ceba : q11EdgeS003G029082P05AtanSeries.lo = N3.frac (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fab1a0e9fd59e05 : q11EdgeS003G029082P05AtanSeries.hi = N3.frac (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanSeries_exact : atser q11EdgeS003G029082P05AtanRatio = q11EdgeS003G029082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P05AtanRatio q11EdgeS003G029082P05AtanDown q11EdgeS003G029082P05AtanUp q11EdgeS003G029082P05AtanH0 q11EdgeS003G029082P05AtanP6 q11EdgeS003G029082P05AtanSeries
    q11EdgeS003G029082P05AtanDown_exact q11EdgeS003G029082P05AtanUp_exact q11EdgeS003G029082P05AtanH0_exact q11EdgeS003G029082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P05AtanDown = N3.frac (1923395289) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G029082P05AtanUp = N3.frac (30774324625) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P05AtanH0 = N3.frac (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3ebb29d07b3f810d
  have hBridge7 : q11EdgeS003G029082P05AtanP6 = N3.frac (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_3b98005a699efb9d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1923395289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1923395289 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1923395289 : Int) * (903952894774202193374542897972445376642798855024537141992561756137018792068681165463053176665331388980271808717 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (1738658739286613217470062822488609089244589953528788718314017354795508783169371918094665983554583123188481310825786934213 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanH0) = N3.frac (1738658739286613217470062822488609089244589953528788718314017354795508783169371918094665983554583123188481310825786934213) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1923395289 : Int) * (2563436571060852672478781009174019213471809602024980646520471879754682006831818080821162587801989617569663977121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4930501824428757762568747345507974336387163922839812635833649855577129847633384711956445372881395695260403322907535182969 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanP6) = N3.frac (4930501824428757762568747345507974336387163922839812635833649855577129847633384711956445372881395695260403322907535182969) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4930501824428757762568747345507974336387163922839812635833649855577129847633384711956445372881395695260403322907535182969 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (4930501824428757762568747345507974336387163922839812635833649855577129847633384711956445372881395695260403322907535182969 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanP6) / (13 : Rat)) = N3.frac (4930501824428757762568747345507974336387163922839812635833649855577129847633384711956445372881395695260403322907535182969) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1738658739286613217470062822488609089244589953528788718314017354795508783169371918094665983554583123188481310825786934213 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (4930501824428757762568747345507974336387163922839812635833649855577129847633384711956445372881395695260403322907535182969 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanH0) - ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanP6) / (13 : Rat))) = N3.frac (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1738658739286613217470062822488609089244589953528788718314017354795508783169371918094665983554583123188481310825786934213 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (4930501824428757762568747345507974336387163922839812635833649855577129847633384711956445372881395695260403322907535182969 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (106737588822221436306449883977298937555322013338183284919574870766918250635343482488991948068103282083208202912002641806592706308180779066999289 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanH0) + ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanP6) / (13 : Rat))) = N3.frac (106737588822221436306449883977298937555322013338183284919574870766918250635343482488991948068103282083208202912002641806592706308180779066999289) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30774324625 : Int) * 68719476736 - (1923395289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G029082P05AtanUp - q11EdgeS003G029082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((106737588822221436306449883977298937555322013338183284919574870766918250635343482488991948068103282083208202912002641806592706308180779066999289 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanH0) + ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P05AtanUp - q11EdgeS003G029082P05AtanDown)) = N3.frac (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082P05AtanSeries.lo = N3.frac (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52dbeb2b37b2ceba
  have hBridge52 : q11EdgeS003G029082P05AtanSeries.hi = N3.frac (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0fab1a0e9fd59e05
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanH0) - ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanP6) / (13 : Rat))) = q11EdgeS003G029082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanH0) + ((q11EdgeS003G029082P05AtanDown * q11EdgeS003G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P05AtanUp - q11EdgeS003G029082P05AtanDown)) = q11EdgeS003G029082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_259bfeed220bbf98 : q11EdgeS003G029082P05AtanShifted.lo = N3.frac (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8eaa85b533dc38e : q11EdgeS003G029082P05AtanShifted.hi = N3.frac (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanShifted_exact : atanS q11EdgeS003G029082P05AtanReduced = q11EdgeS003G029082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P05AtanReduced q11EdgeS003G029082P05AtanRatio q11EdgeS003G029082P05AtanIndex q11EdgeS003G029082P05AtanSeries q11EdgeS003G029082P05AtanShifted
    q11EdgeS003G029082P05AtanIndex_exact q11EdgeS003G029082P05AtanRatio_exact q11EdgeS003G029082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P05AtanSeries.lo = N3.frac (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52dbeb2b37b2ceba
  have hBridge9 : q11EdgeS003G029082P05AtanSeries.hi = N3.frac (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0fab1a0e9fd59e05
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (106737588822221436302653397572488794078144077882142144680556754546331594905751572100197558085425575855001739974883967121242195749541976976113159 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P05AtanSeries.lo) = N3.frac (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (106737588825690739261218553570346428303231046822108126810138861256600313210587527400383737128932050058846007559097002559308162527431782981976569 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P05AtanSeries.hi) = N3.frac (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P05AtanShifted.lo = N3.frac (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_259bfeed220bbf98
  have hBridge21 : q11EdgeS003G029082P05AtanShifted.hi = N3.frac (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8eaa85b533dc38e
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P05AtanSeries.lo) = q11EdgeS003G029082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P05AtanSeries.hi) = q11EdgeS003G029082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9cb80aca2f09935e : q11EdgeS003G029082P05AtanPositive.lo = N3.frac (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1f2fd6a6e9c9db1 : q11EdgeS003G029082P05AtanPositive.hi = N3.frac (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P05AtanPositive_exact : atanP q11EdgeS003G029082P05AtanMagnitude = q11EdgeS003G029082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P05AtanMagnitude q11EdgeS003G029082P05AtanReduced q11EdgeS003G029082P05AtanShifted q11EdgeS003G029082P05AtanPositive
    q11EdgeS003G029082P05AtanReduced_exact q11EdgeS003G029082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P05AtanMagnitude = N3.frac (3742655601944656239277) (1047748789525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt7 : (1 : Int) * 1047748789525000000000 < (3742655601944656239277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694906812419656239276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P05AtanShifted.lo = N3.frac (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_259bfeed220bbf98
  have hBridge24 : q11EdgeS003G029082P05AtanShifted.hi = N3.frac (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8eaa85b533dc38e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (99298309188699173431206914301829143549770234310835309358786179480378266187883280825995861536293704318626397099578350522595213792703602133004625849567375574697 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P05AtanShifted.hi) = N3.frac (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (99298309188368314917737768157348513911418594274311728399642322556040534713880731539170918027625172370942146697393165925892103820926021321939936392231175272791 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P05AtanShifted.lo) = N3.frac (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P05AtanPositive.lo = N3.frac (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cb80aca2f09935e
  have hBridge46 : q11EdgeS003G029082P05AtanPositive.hi = N3.frac (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1f2fd6a6e9c9db1
  have hInt47 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P05AtanShifted.hi) = q11EdgeS003G029082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P05AtanShifted.lo) = q11EdgeS003G029082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P05AtanValue_exact : atanI q11EdgeS003G029082P05AtanArgument = q11EdgeS003G029082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P05AtanArgument q11EdgeS003G029082P05AtanMagnitude q11EdgeS003G029082P05AtanPositive q11EdgeS003G029082P05AtanValue
    q11EdgeS003G029082P05AtanMagnitude_exact q11EdgeS003G029082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P05AtanArgument = N3.frac (3742655601944656239277) (1047748789525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1047748789525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047748789524999999999 rfl
  have hInt7 : (0 : Int) * 1047748789525000000000 ≤ (3742655601944656239277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3742655601944656239277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P05AtanPositive.lo = N3.frac (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cb80aca2f09935e
  have hBridge10 : q11EdgeS003G029082P05AtanPositive.hi = N3.frac (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1f2fd6a6e9c9db1
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1426985645201 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254111363791625832789296521230983054382325336013538951093366966357017461728448697036109627624636270705580766124746783415368843193318954222610098428391161069568 rfl
  have hInt13 : (472130347758362683653527648494776372430855870870573617985509492228304603752329352145900538809259526006423099613826918257510290054004779063974305440888756582743 : Int) * 1099511627776 < ((1426985645201 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109671417718325415930640044616963215061672165010463738077518878332892501972306963588648993257602393857580875939189438640365224921802681105389901571608838930431 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P05AtanPositive.lo) = N3.frac (1426985645201) 1099511627776 := root129_rdn_cert (1426985645201 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1426985645203 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 254111366989600073414528790260745168270276489701099654268796243509248604972652735144227981842840341394029603776720614583958011767056126905461044366461594763263 rfl
  have hInt17 : (472130347758693542168815708546806758312807193736336930291873336657762348672186330656175032136431836257231143120423296177029208236102040985317665238800565061289 : Int) * 1099511627776 ≤ (1426985645203 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 109671414520351175305407775587201101173721011322903034902089601180661358728102925480530639039398323169132038287215607471776056348065508422538955633538405236736 rfl
  have hBridge18 : (rup q11EdgeS003G029082P05AtanPositive.hi) = N3.frac (1426985645203) 1099511627776 := root129_rup_cert (1426985645203 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P05AtanValue.lo = N3.frac (1426985645201) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G029082P05AtanValue.hi = N3.frac (1426985645203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426985645201 : Int) * 1099511627776 = (1426985645201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P05AtanPositive.lo) = q11EdgeS003G029082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1426985645203 : Int) * 1099511627776 = (1426985645203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P05AtanPositive.hi) = q11EdgeS003G029082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P05 : EV := ⟨⟨((-363751962585 : Rat) / 1099511627776), ((-181875981291 : Rat) / 549755813888)⟩, ⟨((897829043961 : Rat) / 2199023255552), ((897829043963 : Rat) / 2199023255552)⟩, ⟨((1426985645201 : Rat) / 1099511627776), ((1426985645203 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G029082P05AtU_exact : edge q11EdgeS003G029082P05U q11EdgeS003G029082Y = q11EdgeS003G029082P05 := by
  refine q11Edge082_exact q11EdgeS003G029082P05U q11EdgeS003G029082Y q11EdgeS003G029082P05LogArgument q11EdgeS003G029082P05AtanArgument q11EdgeS003G029082P05LogValue q11EdgeS003G029082P05AtanValue q11EdgeS003G029082P05
    q11EdgeS003G029082P05LogArgument_exact q11EdgeS003G029082P05AtanArgument_exact q11EdgeS003G029082P05LogValue_exact q11EdgeS003G029082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P05U = N3.frac (3742655601944656239277) (2583734293850315802500) := rfl
  have hBridge5 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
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
  have hInt17 : 0 < (2583734293850315802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2583734293850315802499 rfl
  have hInt18 : (0 : Int) * 2583734293850315802500 ≤ (3742655601944656239277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3742655601944656239277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P05LogValue.lo = N3.frac (897829043961) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G029082P05LogValue.hi = N3.frac (897829043963) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (897829043961 : Int) * (2199023255552 : Int) = (897829043961 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.lo) = N3.frac (897829043961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (897829043963 : Int) * (2199023255552 : Int) = (897829043963 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.hi) = N3.frac (897829043963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P05AtanValue.lo = N3.frac (1426985645201) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G029082P05AtanValue.hi = N3.frac (1426985645203) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((897829043961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1301194211591 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1301194211591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3742655601944656239277 : Int) * (-1301194211591 : Int) * (5681691798344069268996861460480000 : Int) = (-4869921805229016501681555062859707 : Int) * 2583734293850315802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4869921805229016501681555062859707) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (1426985645201 : Int) * (8877643434912608232807596032 : Int) = (4672257757590308985373515625 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.lo) = N3.frac (4672257757590308985373515625) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4869921805229016501681555062859707 : Int) * 8877643434912608232807596032 + (4672257757590308985373515625 : Int) * 5681691798344069268996861460480000) * (5681691798344069268996861460480000 : Int) = (-1879676840371218751042505062859707 : Int) * 5681691798344069268996861460480000 * 8877643434912608232807596032 := rfl
  have hBridge57 : ((q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.lo)) = N3.frac (-1879676840371218751042505062859707) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((897829043963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1301194211589 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1301194211589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2583734293850315802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3742655601944656239277 : Int) * (-1301194211589 : Int) * (5681691798344069268996861460480000 : Int) = (-4869921805221531190477665750381153 : Int) * 2583734293850315802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4869921805221531190477665750381153) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (1426985645203 : Int) * (8877643434912608232807596032 : Int) = (4672257757596857415308046875 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.hi) = N3.frac (4672257757596857415308046875) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4869921805221531190477665750381153 : Int) * 8877643434912608232807596032 + (4672257757596857415308046875 : Int) * 5681691798344069268996861460480000) * (5681691798344069268996861460480000 : Int) = (-1879676840359542444680515750381153 : Int) * 5681691798344069268996861460480000 * 8877643434912608232807596032 := rfl
  have hBridge77 : ((q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.hi)) = N3.frac (-1879676840359542444680515750381153) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5681691798344069268996861460480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-363751962585 : Int) * 5681691798344069268996861460480000 ≤ (-1879676840371218751042505062859707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1346008633076211825351771048378368 rfl
  have hInt80 : (-1879676840371218751042505062859707 : Int) * 1099511627776 < ((-363751962585 : Int)+1) * 5681691798344069268996861460480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4335683165267857443645090412101631 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.lo))) = N3.frac (-363751962585) 1099511627776 := root129_rdn_cert (-363751962585 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5681691798344069268996861460480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-363751962582 : Int)-1) * 5681691798344069268996861460480000 < (-1879676840359542444680515750381153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2820859650870206944168065758134271 rfl
  have hInt84 : (-1879676840359542444680515750381153 : Int) * 1099511627776 ≤ (-363751962582 : Int) * 5681691798344069268996861460480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860832147473862324828795702345728 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.hi))) = N3.frac (-363751962582) 1099511627776 := root129_rup_cert (-363751962582 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P05.g.lo = N3.frac (-363751962585) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-363751962585 : Int) * 1099511627776 = (-363751962585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.lo))) = q11EdgeS003G029082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P05.g.hi = N3.frac (-181875981291) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-363751962582 : Int) * 549755813888 = (-181875981291 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P05AtanValue.hi))) = q11EdgeS003G029082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P05.l.lo = N3.frac (897829043961) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897829043961 : Int) * 2199023255552 = (897829043961 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.lo) = q11EdgeS003G029082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P05.l.hi = N3.frac (897829043963) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (897829043963 : Int) * 2199023255552 = (897829043963 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P05LogValue.hi) = q11EdgeS003G029082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P05.a.lo = N3.frac (1426985645201) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1426985645201 : Int) * 1099511627776 = (1426985645201 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G029082P05AtanValue.lo = q11EdgeS003G029082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P05.a.hi = N3.frac (1426985645203) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1426985645203 : Int) * 1099511627776 = (1426985645203 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G029082P05AtanValue.hi = q11EdgeS003G029082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P05_exact : edge (q11EdgeS003G029082X - pinnedEdge 5) q11EdgeS003G029082Y = q11EdgeS003G029082P05 := by
  rw [q11EdgeS003G029082P05U_exact]
  exact q11EdgeS003G029082P05AtU_exact

end Li2Lean.P0.Q11Data
end
