/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G001.Coordinates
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
def q11EdgeS000G001082P01U : Rat := ((1269624565522379618663 : Rat) / 625000827261272622500)
def q11EdgeS000G001082P01LogArgument : Rat := ((1611949248778416067275291229184501297907569 : Rat) / 390626034077275139338180998268027506250000)
def q11EdgeS000G001082P01AtanArgument : Rat := ((1269624565522379618663 : Rat) / 1646633087500000000)
theorem q11EdgeS000G001082P01U_exact : q11EdgeS000G001082X - pinnedEdge 1 = q11EdgeS000G001082P01U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (12 : Int) * 1250001654522545245000) * (625000827261272622500 : Int) = (1269624565522379618663 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 1) = N3.frac (1269624565522379618663) (625000827261272622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P01U = N3.frac (1269624565522379618663) (625000827261272622500) := rfl
  have hInt9 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269624565522379618663 : Int) * 625000827261272622500 = (1269624565522379618663 : Int) * 625000827261272622500 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 1) = q11EdgeS000G001082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P01LogArgument_exact : q11EdgeS000G001082P01U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P01LogArgument := by
  have hBridge1 : q11EdgeS000G001082P01U = N3.frac (1269624565522379618663) (625000827261272622500) := rfl
  have hInt2 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269624565522379618663 : Int) * (1269624565522379618663 : Int) * (390626034077275139338180998268027506250000 : Int) = (1611946537377891217492634979184501297907569 : Int) * 625000827261272622500 * 625000827261272622500 := rfl
  have hBridge6 : (q11EdgeS000G001082P01U * q11EdgeS000G001082P01U) = N3.frac (1611946537377891217492634979184501297907569) (390626034077275139338180998268027506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01U ^ 2) = (q11EdgeS000G001082P01U * q11EdgeS000G001082P01U) := pow_two q11EdgeS000G001082P01U
  have hBridge8 : (q11EdgeS000G001082P01U ^ 2) = N3.frac (1611946537377891217492634979184501297907569) (390626034077275139338180998268027506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611946537377891217492634979184501297907569 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 390626034077275139338180998268027506250000) * (390626034077275139338180998268027506250000 : Int) = (1611949248778416067275291229184501297907569 : Int) * 390626034077275139338180998268027506250000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P01U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (1611949248778416067275291229184501297907569) (390626034077275139338180998268027506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P01LogArgument = N3.frac (1611949248778416067275291229184501297907569) (390626034077275139338180998268027506250000) := rfl
  have hInt23 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1611949248778416067275291229184501297907569 : Int) * 390626034077275139338180998268027506250000 = (1611949248778416067275291229184501297907569 : Int) * 390626034077275139338180998268027506250000 := rfl
  have hBridge26 : ((q11EdgeS000G001082P01U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P01AtanArgument_exact : q11EdgeS000G001082P01U / q11EdgeS000G001082Y = q11EdgeS000G001082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P01U = N3.frac (1269624565522379618663) (625000827261272622500) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269624565522379618663 : Int) * 250000330904509049 * (1646633087500000000 : Int) = (1269624565522379618663 : Int) * 625000827261272622500 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P01U / q11EdgeS000G001082Y) = N3.frac (1269624565522379618663) (1646633087500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P01AtanArgument = N3.frac (1269624565522379618663) (1646633087500000000) := rfl
  have hInt10 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269624565522379618663 : Int) * 1646633087500000000 = (1269624565522379618663 : Int) * 1646633087500000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P01U / q11EdgeS000G001082Y) = q11EdgeS000G001082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P01LogK : Int := 2
def q11EdgeS000G001082P01LogDown : Rat := ((567152720185 : Rat) / 549755813888)
def q11EdgeS000G001082P01LogUp : Rat := ((1134305440371 : Rat) / 1099511627776)
def q11EdgeS000G001082P01LogY : Rat := ((17396906297 : Rat) / 1116908534073)
theorem q11EdgeS000G001082P01LogK_exact : logRed q11EdgeS000G001082P01LogArgument = q11EdgeS000G001082P01LogK := by
  have hBridge1 : q11EdgeS000G001082P01LogArgument = N3.frac (1611949248778416067275291229184501297907569) (390626034077275139338180998268027506250000) := rfl
  have hInt2 : (390626034077275139338180998268027506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-134390736901362216129474963812989594265471 : Int) * 1611949248778416067275291229184501297907569 + (554574013231472941756644588544149993463409 : Int) * 390626034077275139338180998268027506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P01LogArgument.num = (1611949248778416067275291229184501297907569 : Int) ∧ q11EdgeS000G001082P01LogArgument.den = (390626034077275139338180998268027506250000 : Nat) := N3.canonical hInt2 (-134390736901362216129474963812989594265471) (554574013231472941756644588544149993463409) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1611949248778416067275291229184501297907569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1611949248778416067275291229184501297907569 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1611949248778416067275291229184501297907569 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390626034077275139338180998268027506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390626034077275139338180998268027506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390626034077275139338180998268027506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1611949248778416067275291229184501297907569 : Int) * 1 * (1562504136309100557352723993072110025000000 : Int) = (1611949248778416067275291229184501297907569 : Int) * 390626034077275139338180998268027506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P01LogArgument / pow2z (2 : Int)) = N3.frac (1611949248778416067275291229184501297907569) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1611949248778416067275291229184501297907569 : Int) * 3 ≤ (4 : Int) * 1562504136309100557352723993072110025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414168798901154027585022284734936206277293 rfl
  have hBridge42 : (q11EdgeS000G001082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt45 : (2 : Int) * 1562504136309100557352723993072110025000000 ≤ (1611949248778416067275291229184501297907569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710839473717047087120425701409283843722707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1611949248778416067275291229184501297907569 : Int) - (Nat.log2 390626034077275139338180998268027506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G001082P01LogDown_exact : rdn (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK) = q11EdgeS000G001082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogArgument = N3.frac (1611949248778416067275291229184501297907569) (390626034077275139338180998268027506250000) := rfl
  have hInt10 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1611949248778416067275291229184501297907569 : Int) * 1 * (1562504136309100557352723993072110025000000 : Int) = (1611949248778416067275291229184501297907569 : Int) * 390626034077275139338180998268027506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK) = N3.frac (1611949248778416067275291229184501297907569) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562504136309100557352723993072110025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134305440370 : Int) * 1562504136309100557352723993072110025000000 ≤ (1611949248778416067275291229184501297907569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615815518253754124382308020419184731036544 rfl
  have hInt18 : (1611949248778416067275291229184501297907569 : Int) * 1099511627776 < ((1134305440370 : Int)+1) * 1562504136309100557352723993072110025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946688618055346432970415972652925293963455 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK)) = N3.frac (1134305440370) 1099511627776 := root129_rdn_cert (1134305440370 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P01LogDown = N3.frac (567152720185) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134305440370 : Int) * 549755813888 = (567152720185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK)) = q11EdgeS000G001082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P01LogUp_exact : rup (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK) = q11EdgeS000G001082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogArgument = N3.frac (1611949248778416067275291229184501297907569) (390626034077275139338180998268027506250000) := rfl
  have hInt10 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1611949248778416067275291229184501297907569 : Int) * 1 * (1562504136309100557352723993072110025000000 : Int) = (1611949248778416067275291229184501297907569 : Int) * 390626034077275139338180998268027506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK) = N3.frac (1611949248778416067275291229184501297907569) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562504136309100557352723993072110025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134305440371 : Int)-1) * 1562504136309100557352723993072110025000000 < (1611949248778416067275291229184501297907569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615815518253754124382308020419184731036543 rfl
  have hInt18 : (1611949248778416067275291229184501297907569 : Int) * 1099511627776 ≤ (1134305440371 : Int) * 1562504136309100557352723993072110025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946688618055346432970415972652925293963456 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK)) = N3.frac (1134305440371) 1099511627776 := root129_rup_cert (1134305440371 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P01LogUp = N3.frac (1134305440371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134305440371 : Int) * 1099511627776 = (1134305440371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P01LogArgument / pow2z q11EdgeS000G001082P01LogK)) = q11EdgeS000G001082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P01LogY_exact : logCoordinate q11EdgeS000G001082P01LogDown = q11EdgeS000G001082P01LogY := by
  have hBridge1 : q11EdgeS000G001082P01LogDown = N3.frac (567152720185) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567152720185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17396906297 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P01LogDown - (1 : Rat)) = N3.frac (17396906297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567152720185 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116908534073 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P01LogDown + (1 : Rat)) = N3.frac (1116908534073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17396906297 : Int) * 549755813888 * (1116908534073 : Int) = (17396906297 : Int) * 549755813888 * (1116908534073 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P01LogDown - (1 : Rat)) / (q11EdgeS000G001082P01LogDown + (1 : Rat))) = N3.frac (17396906297) (1116908534073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P01LogDown = ((q11EdgeS000G001082P01LogDown - (1 : Rat)) / (q11EdgeS000G001082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P01LogDown = N3.frac (17396906297) (1116908534073) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt23 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17396906297 : Int) * 1116908534073 = (17396906297 : Int) * 1116908534073 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P01LogDown = q11EdgeS000G001082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P01LogH0 : Rat := ((387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036 : Rat) / 387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955)
def q11EdgeS000G001082P01LogH1 : Rat := ((103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809 : Rat) / 310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395)
def q11EdgeS000G001082P01LogH2 : Rat := ((49836828166563165541750883112176969202305808446571367142817529923949162016 : Rat) / 249140958322704597416279457594912026431451835644098478192720400184682113755)
def q11EdgeS000G001082P01LogH3 : Rat := ((5707209647739152305917319535258828162179674946717 : Rat) / 39942928938225674257326536893050580588853522229519)
def q11EdgeS000G001082P01LogH4 : Rat := ((508335380721275377997500 : Rat) / 4574110469445358607220873)
def q11EdgeS000G001082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P01LogP1 : Rat := ((302652348706598252209 : Rat) / 1247484673485097801969329)
def q11EdgeS000G001082P01LogP2 : Rat := ((91598444177620344746781163488813573379681 : Rat) / 1556218010580221074960774164664308334630656710241)
def q11EdgeS000G001082P01LogP3 : Rat := ((27722484268227026951152972522896904517429905814106363753965329 : Rat) / 1941358116800295564282697072168145660504819498525442687216003118322198289)
def q11EdgeS000G001082P01LogP4 : Rat := ((8390274975760630434646444036135260316205921885570470536794745018218781564583661761 : Rat) / 2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081)
def q11EdgeS000G001082P01LogP5 : Rat := ((2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049 : Rat) / 3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649)
def q11EdgeS000G001082P01LogP6 : Rat := ((768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241 : Rat) / 3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521)
theorem q11EdgeS000G001082P01LogH6_exact : hsum (q11EdgeS000G001082P01LogY ^ 2) 6 0 = q11EdgeS000G001082P01LogH6 := by
  have hBridge1 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt2 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge6 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge8 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P01LogH5_exact : hsum (q11EdgeS000G001082P01LogY ^ 2) 5 1 = q11EdgeS000G001082P01LogH5 := by
  have hBridge1 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt2 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge6 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge8 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302652348706598252209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247484673485097801969329 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH6)) = q11EdgeS000G001082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 5 0 q11EdgeS000G001082P01LogH6 q11EdgeS000G001082P01LogH5 q11EdgeS000G001082P01LogH6_exact hBridge32
theorem q11EdgeS000G001082P01LogH4_exact : hsum (q11EdgeS000G001082P01LogY ^ 2) 4 2 = q11EdgeS000G001082P01LogH4 := by
  have hBridge1 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt2 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge6 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge8 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogH4 = N3.frac (508335380721275377997500) (4574110469445358607220873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13722331408336075821662619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302652348706598252209 : Int) * (1 : Int) * (13722331408336075821662619 : Int) = (302652348706598252209 : Int) * 1247484673485097801969329 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH5) = N3.frac (302652348706598252209) (13722331408336075821662619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13722331408336075821662619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4574110469445358607220873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13722331408336075821662619 + (302652348706598252209 : Int) * 9) * (4574110469445358607220873 : Int) = (508335380721275377997500 : Int) * 9 * 13722331408336075821662619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH5)) = N3.frac (508335380721275377997500) (4574110469445358607220873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4574110469445358607220873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4574110469445358607220873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508335380721275377997500 : Int) * 4574110469445358607220873 = (508335380721275377997500 : Int) * 4574110469445358607220873 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH5)) = q11EdgeS000G001082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 4 1 q11EdgeS000G001082P01LogH5 q11EdgeS000G001082P01LogH4 q11EdgeS000G001082P01LogH5_exact hBridge32
theorem q11EdgeS000G001082P01LogH3_exact : hsum (q11EdgeS000G001082P01LogY ^ 2) 3 3 = q11EdgeS000G001082P01LogH3 := by
  have hBridge1 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt2 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge6 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge8 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogH3 = N3.frac (5707209647739152305917319535258828162179674946717) (39942928938225674257326536893050580588853522229519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P01LogH4 = N3.frac (508335380721275377997500) (4574110469445358607220873) := rfl
  have hInt19 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4574110469445358607220873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5706132705460810608189505270435797226979074604217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302652348706598252209 : Int) * (508335380721275377997500 : Int) * (5706132705460810608189505270435797226979074604217 : Int) = (153848896905956818259180689004419314371477500 : Int) * 1247484673485097801969329 * 4574110469445358607220873 := rfl
  have hBridge23 : ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH4) = N3.frac (153848896905956818259180689004419314371477500) (5706132705460810608189505270435797226979074604217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5706132705460810608189505270435797226979074604217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39942928938225674257326536893050580588853522229519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5706132705460810608189505270435797226979074604217 + (153848896905956818259180689004419314371477500 : Int) * 7) * (39942928938225674257326536893050580588853522229519 : Int) = (5707209647739152305917319535258828162179674946717 : Int) * 7 * 5706132705460810608189505270435797226979074604217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH4)) = N3.frac (5707209647739152305917319535258828162179674946717) (39942928938225674257326536893050580588853522229519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39942928938225674257326536893050580588853522229519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39942928938225674257326536893050580588853522229519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5707209647739152305917319535258828162179674946717 : Int) * 39942928938225674257326536893050580588853522229519 = (5707209647739152305917319535258828162179674946717 : Int) * 39942928938225674257326536893050580588853522229519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH4)) = q11EdgeS000G001082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 3 2 q11EdgeS000G001082P01LogH4 q11EdgeS000G001082P01LogH3 q11EdgeS000G001082P01LogH4_exact hBridge32
theorem q11EdgeS000G001082P01LogH2_exact : hsum (q11EdgeS000G001082P01LogY ^ 2) 2 4 = q11EdgeS000G001082P01LogH2 := by
  have hBridge1 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt2 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge6 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge8 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogH2 = N3.frac (49836828166563165541750883112176969202305808446571367142817529923949162016) (249140958322704597416279457594912026431451835644098478192720400184682113755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P01LogH3 = N3.frac (5707209647739152305917319535258828162179674946717) (39942928938225674257326536893050580588853522229519) := rfl
  have hInt19 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39942928938225674257326536893050580588853522229519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49828191664540919483255891518982405286290367128819695638544080036936422751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302652348706598252209 : Int) * (5707209647739152305917319535258828162179674946717 : Int) * (49828191664540919483255891518982405286290367128819695638544080036936422751 : Int) = (1727300404449211698998318638912783203088263550334300854689977402547853 : Int) * 1247484673485097801969329 * 39942928938225674257326536893050580588853522229519 := rfl
  have hBridge23 : ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH3) = N3.frac (1727300404449211698998318638912783203088263550334300854689977402547853) (49828191664540919483255891518982405286290367128819695638544080036936422751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49828191664540919483255891518982405286290367128819695638544080036936422751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249140958322704597416279457594912026431451835644098478192720400184682113755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49828191664540919483255891518982405286290367128819695638544080036936422751 + (1727300404449211698998318638912783203088263550334300854689977402547853 : Int) * 5) * (249140958322704597416279457594912026431451835644098478192720400184682113755 : Int) = (49836828166563165541750883112176969202305808446571367142817529923949162016 : Int) * 5 * 49828191664540919483255891518982405286290367128819695638544080036936422751 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH3)) = N3.frac (49836828166563165541750883112176969202305808446571367142817529923949162016) (249140958322704597416279457594912026431451835644098478192720400184682113755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249140958322704597416279457594912026431451835644098478192720400184682113755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249140958322704597416279457594912026431451835644098478192720400184682113755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49836828166563165541750883112176969202305808446571367142817529923949162016 : Int) * 249140958322704597416279457594912026431451835644098478192720400184682113755 = (49836828166563165541750883112176969202305808446571367142817529923949162016 : Int) * 249140958322704597416279457594912026431451835644098478192720400184682113755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH3)) = q11EdgeS000G001082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 2 3 q11EdgeS000G001082P01LogH3 q11EdgeS000G001082P01LogH2 q11EdgeS000G001082P01LogH3_exact hBridge32
theorem q11EdgeS000G001082P01LogH1_exact : hsum (q11EdgeS000G001082P01LogY ^ 2) 1 5 = q11EdgeS000G001082P01LogH1 := by
  have hBridge1 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt2 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge6 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge8 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogH1 = N3.frac (103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809) (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P01LogH2 = N3.frac (49836828166563165541750883112176969202305808446571367142817529923949162016) (249140958322704597416279457594912026431451835644098478192720400184682113755) := rfl
  have hInt19 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249140958322704597416279457594912026431451835644098478192720400184682113755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302652348706598252209 : Int) * (49836828166563165541750883112176969202305808446571367142817529923949162016 : Int) * (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) = (15083233096697492819657391511173415745348040863845161996419854148741992048843848139475770893344 : Int) * 1247484673485097801969329 * 249140958322704597416279457594912026431451835644098478192720400184682113755 := rfl
  have hBridge23 : ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH2) = N3.frac (15083233096697492819657391511173415745348040863845161996419854148741992048843848139475770893344) (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 + (15083233096697492819657391511173415745348040863845161996419854148741992048843848139475770893344 : Int) * 3) * (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) = (103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809 : Int) * 3 * 310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH2)) = N3.frac (103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809) (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809 : Int) * 310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 = (103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809 : Int) * 310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH2)) = q11EdgeS000G001082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 1 4 q11EdgeS000G001082P01LogH2 q11EdgeS000G001082P01LogH1 q11EdgeS000G001082P01LogH2_exact hBridge32
theorem q11EdgeS000G001082P01LogH0_exact : hsum (q11EdgeS000G001082P01LogY ^ 2) 0 6 = q11EdgeS000G001082P01LogH0 := by
  have hBridge1 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt2 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge6 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge8 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P01LogH0 = N3.frac (387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036) (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P01LogH1 = N3.frac (103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809) (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395) := rfl
  have hInt19 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302652348706598252209 : Int) * (103614925581417865641593066926052029064510805795896370770390355253018995456084089572206169570566809 : Int) * (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) = (31359300588275507524172135156127642470898766831081450063311812664724392933839004754416443267672078357486719328866331081 : Int) * 1247484673485097801969329 * 310799527044963504446320228603622566946296373265097576825181806196610760392105737172200081399020395 := rfl
  have hBridge23 : ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH1) = N3.frac (31359300588275507524172135156127642470898766831081450063311812664724392933839004754416443267672078357486719328866331081) (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 + (31359300588275507524172135156127642470898766831081450063311812664724392933839004754416443267672078357486719328866331081 : Int) * 1) * (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) = (387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036 : Int) * 1 * 387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH1)) = N3.frac (387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036) (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036 : Int) * 387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 = (387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036 : Int) * 387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P01LogY ^ 2) * q11EdgeS000G001082P01LogH1)) = q11EdgeS000G001082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 0 5 q11EdgeS000G001082P01LogH1 q11EdgeS000G001082P01LogH0 q11EdgeS000G001082P01LogH1_exact hBridge32
theorem q11EdgeS000G001082P01LogP0_exact : (q11EdgeS000G001082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P01LogP0 := by
  have hBridge1 : q11EdgeS000G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P01LogP1_exact : (q11EdgeS000G001082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P01LogP1 := by
  have hBridge1 : q11EdgeS000G001082P01LogP1 = N3.frac (302652348706598252209) (1247484673485097801969329) := rfl
  have hBridge2 : q11EdgeS000G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt4 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge8 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge10 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (302652348706598252209 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1 * 1247484673485097801969329 := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogP0 * (q11EdgeS000G001082P01LogY ^ 2)) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302652348706598252209 : Int) * 1247484673485097801969329 = (302652348706598252209 : Int) * 1247484673485097801969329 := rfl
  have hBridge19 : (q11EdgeS000G001082P01LogP0 * (q11EdgeS000G001082P01LogY ^ 2)) = q11EdgeS000G001082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 0 q11EdgeS000G001082P01LogP0 q11EdgeS000G001082P01LogP1 q11EdgeS000G001082P01LogP0_exact hBridge19
theorem q11EdgeS000G001082P01LogP2_exact : (q11EdgeS000G001082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P01LogP2 := by
  have hBridge1 : q11EdgeS000G001082P01LogP2 = N3.frac (91598444177620344746781163488813573379681) (1556218010580221074960774164664308334630656710241) := rfl
  have hBridge2 : q11EdgeS000G001082P01LogP1 = N3.frac (302652348706598252209) (1247484673485097801969329) := rfl
  have hBridge3 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt4 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge8 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge10 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge9.trans hBridge8
  have hInt11 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1556218010580221074960774164664308334630656710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302652348706598252209 : Int) * (302652348706598252209 : Int) * (1556218010580221074960774164664308334630656710241 : Int) = (91598444177620344746781163488813573379681 : Int) * 1247484673485097801969329 * 1247484673485097801969329 := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogP1 * (q11EdgeS000G001082P01LogY ^ 2)) = N3.frac (91598444177620344746781163488813573379681) (1556218010580221074960774164664308334630656710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1556218010580221074960774164664308334630656710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1556218010580221074960774164664308334630656710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91598444177620344746781163488813573379681 : Int) * 1556218010580221074960774164664308334630656710241 = (91598444177620344746781163488813573379681 : Int) * 1556218010580221074960774164664308334630656710241 := rfl
  have hBridge19 : (q11EdgeS000G001082P01LogP1 * (q11EdgeS000G001082P01LogY ^ 2)) = q11EdgeS000G001082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 1 q11EdgeS000G001082P01LogP1 q11EdgeS000G001082P01LogP2 q11EdgeS000G001082P01LogP1_exact hBridge19
theorem q11EdgeS000G001082P01LogP3_exact : (q11EdgeS000G001082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P01LogP3 := by
  have hBridge1 : q11EdgeS000G001082P01LogP3 = N3.frac (27722484268227026951152972522896904517429905814106363753965329) (1941358116800295564282697072168145660504819498525442687216003118322198289) := rfl
  have hBridge2 : q11EdgeS000G001082P01LogP2 = N3.frac (91598444177620344746781163488813573379681) (1556218010580221074960774164664308334630656710241) := rfl
  have hBridge3 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt4 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge8 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge10 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge9.trans hBridge8
  have hInt11 : (1556218010580221074960774164664308334630656710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1941358116800295564282697072168145660504819498525442687216003118322198289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91598444177620344746781163488813573379681 : Int) * (302652348706598252209 : Int) * (1941358116800295564282697072168145660504819498525442687216003118322198289 : Int) = (27722484268227026951152972522896904517429905814106363753965329 : Int) * 1556218010580221074960774164664308334630656710241 * 1247484673485097801969329 := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogP2 * (q11EdgeS000G001082P01LogY ^ 2)) = N3.frac (27722484268227026951152972522896904517429905814106363753965329) (1941358116800295564282697072168145660504819498525442687216003118322198289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1941358116800295564282697072168145660504819498525442687216003118322198289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1941358116800295564282697072168145660504819498525442687216003118322198289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27722484268227026951152972522896904517429905814106363753965329 : Int) * 1941358116800295564282697072168145660504819498525442687216003118322198289 = (27722484268227026951152972522896904517429905814106363753965329 : Int) * 1941358116800295564282697072168145660504819498525442687216003118322198289 := rfl
  have hBridge19 : (q11EdgeS000G001082P01LogP2 * (q11EdgeS000G001082P01LogY ^ 2)) = q11EdgeS000G001082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 2 q11EdgeS000G001082P01LogP2 q11EdgeS000G001082P01LogP3 q11EdgeS000G001082P01LogP2_exact hBridge19
theorem q11EdgeS000G001082P01LogP4_exact : (q11EdgeS000G001082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P01LogP4 := by
  have hBridge1 : q11EdgeS000G001082P01LogP4 = N3.frac (8390274975760630434646444036135260316205921885570470536794745018218781564583661761) (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081) := rfl
  have hBridge2 : q11EdgeS000G001082P01LogP3 = N3.frac (27722484268227026951152972522896904517429905814106363753965329) (1941358116800295564282697072168145660504819498525442687216003118322198289) := rfl
  have hBridge3 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt4 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge8 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge10 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge9.trans hBridge8
  have hInt11 : (1941358116800295564282697072168145660504819498525442687216003118322198289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27722484268227026951152972522896904517429905814106363753965329 : Int) * (302652348706598252209 : Int) * (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 : Int) = (8390274975760630434646444036135260316205921885570470536794745018218781564583661761 : Int) * 1941358116800295564282697072168145660504819498525442687216003118322198289 * 1247484673485097801969329 := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogP3 * (q11EdgeS000G001082P01LogY ^ 2)) = N3.frac (8390274975760630434646444036135260316205921885570470536794745018218781564583661761) (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8390274975760630434646444036135260316205921885570470536794745018218781564583661761 : Int) * 2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 = (8390274975760630434646444036135260316205921885570470536794745018218781564583661761 : Int) * 2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 := rfl
  have hBridge19 : (q11EdgeS000G001082P01LogP3 * (q11EdgeS000G001082P01LogY ^ 2)) = q11EdgeS000G001082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 3 q11EdgeS000G001082P01LogP3 q11EdgeS000G001082P01LogP4 q11EdgeS000G001082P01LogP3_exact hBridge19
theorem q11EdgeS000G001082P01LogP5_exact : (q11EdgeS000G001082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P01LogP5 := by
  have hBridge1 : q11EdgeS000G001082P01LogP5 = N3.frac (2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049) (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649) := rfl
  have hBridge2 : q11EdgeS000G001082P01LogP4 = N3.frac (8390274975760630434646444036135260316205921885570470536794745018218781564583661761) (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081) := rfl
  have hBridge3 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt4 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge8 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge10 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge9.trans hBridge8
  have hInt11 : (2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8390274975760630434646444036135260316205921885570470536794745018218781564583661761 : Int) * (302652348706598252209 : Int) * (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 : Int) = (2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049 : Int) * 2421814496454261073607690093015240781399711999468292806429988100233330600457966783160000634278081 * 1247484673485097801969329 := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogP4 * (q11EdgeS000G001082P01LogY ^ 2)) = N3.frac (2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049) (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049 : Int) * 3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 = (2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049 : Int) * 3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 := rfl
  have hBridge19 : (q11EdgeS000G001082P01LogP4 * (q11EdgeS000G001082P01LogY ^ 2)) = q11EdgeS000G001082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 4 q11EdgeS000G001082P01LogP4 q11EdgeS000G001082P01LogP5 q11EdgeS000G001082P01LogP4_exact hBridge19
theorem q11EdgeS000G001082P01LogP6_exact : (q11EdgeS000G001082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P01LogP6 := by
  have hBridge1 : q11EdgeS000G001082P01LogP6 = N3.frac (768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241) (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521) := rfl
  have hBridge2 : q11EdgeS000G001082P01LogP5 = N3.frac (2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049) (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649) := rfl
  have hBridge3 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hInt4 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge8 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge10 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge9.trans hBridge8
  have hInt11 : (3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2539336427708151520431378142860082735081051288720831309905426152026113873069559790316830683079827080049 : Int) * (302652348706598252209 : Int) * (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 : Int) = (768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241 : Int) * 3021176466350720423873537573890959263230931598665771749866349444969374333456530539134458694985465090153115570424018977649 * 1247484673485097801969329 := rfl
  have hBridge15 : (q11EdgeS000G001082P01LogP5 * (q11EdgeS000G001082P01LogY ^ 2)) = N3.frac (768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241) (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241 : Int) * 3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 = (768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241 : Int) * 3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 := rfl
  have hBridge19 : (q11EdgeS000G001082P01LogP5 * (q11EdgeS000G001082P01LogY ^ 2)) = q11EdgeS000G001082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01LogY ^ 2) 5 q11EdgeS000G001082P01LogP5 q11EdgeS000G001082P01LogP6 q11EdgeS000G001082P01LogP5_exact hBridge19
def q11EdgeS000G001082P01LogPositive : QI := ⟨((779250702997 : Rat) / 549755813888), ((389625351499 : Rat) / 274877906944)⟩
theorem q11EdgeS000G001082P01LogPositive_exact : logPos q11EdgeS000G001082P01LogArgument q11EdgeS000G001082P01LogK = q11EdgeS000G001082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P01LogArgument q11EdgeS000G001082P01LogK q11EdgeS000G001082P01LogDown q11EdgeS000G001082P01LogUp q11EdgeS000G001082P01LogY q11EdgeS000G001082P01LogH0 q11EdgeS000G001082P01LogP6 q11EdgeS000G001082P01LogPositive
    q11EdgeS000G001082P01LogDown_exact q11EdgeS000G001082P01LogUp_exact q11EdgeS000G001082P01LogY_exact q11EdgeS000G001082P01LogH0_exact q11EdgeS000G001082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P01LogDown = N3.frac (567152720185) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082P01LogUp = N3.frac (1134305440371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P01LogY = N3.frac (17396906297) (1116908534073) := rfl
  have hBridge7 : q11EdgeS000G001082P01LogH0 = N3.frac (387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036) (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955) := rfl
  have hBridge8 : q11EdgeS000G001082P01LogP6 = N3.frac (768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241) (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567152720185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567152720184 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116908534073 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116908534072 rfl
  have hInt15 : (0 : Int) * 1116908534073 ≤ (17396906297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17396906297 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G001082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17396906297 : Int) * (387749005815597396571294827451162566423773787262271789349578157250401097186521924860343282299735691981340651590411301796036 : Int) * (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 : Int) = (6745633120928855969227965193128658511788430970126554482661133778163159053419912258131466893421920501265837588155309441035426098038692 : Int) * 1116908534073 * 387717646515009121063770655316006438781302888495440707899514845437736372793588085855588865856468019902983164871082435464955 := rfl
  have hBridge21 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0) = N3.frac (6745633120928855969227965193128658511788430970126554482661133778163159053419912258131466893421920501265837588155309441035426098038692) (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6745633120928855969227965193128658511788430970126554482661133778163159053419912258131466893421920501265837588155309441035426098038692 : Int) * (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 : Int) = (13491266241857711938455930386257317023576861940253108965322267556326318106839824516262933786843841002531675176310618882070852196077384 : Int) * 1 * 433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) = N3.frac (13491266241857711938455930386257317023576861940253108965322267556326318106839824516262933786843841002531675176310618882070852196077384) (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4209484560862714282131237751900332144889450812481739586480342657298710077332675965322596271736082521552003861314946217815771163015807797079516952187484723033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17396906297 : Int) * (768536134002094997987552111691441224712640915881192723019219321760006469106848624703135091871450620231203209040571334078241 : Int) * (4209484560862714282131237751900332144889450812481739586480342657298710077332675965322596271736082521552003861314946217815771163015807797079516952187484723033 : Int) = (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577 : Int) * 1116908534073 * 3768871337666390034478500349056695111086251284182992233037216836492533459565025601974986255044505304974019451848724792562838680180341941434527521 := rfl
  have hBridge31 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) = N3.frac (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577) (4209484560862714282131237751900332144889450812481739586480342657298710077332675965322596271736082521552003861314946217815771163015807797079516952187484723033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116908534073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17396906297 : Int) * (17396906297 : Int) * (1247484673485097801969329 : Int) = (302652348706598252209 : Int) * 1116908534073 * 1116908534073 := rfl
  have hBridge36 : (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) = N3.frac (302652348706598252209) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G001082P01LogY ^ 2) = (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogY) := pow_two q11EdgeS000G001082P01LogY
  have hBridge38 : (q11EdgeS000G001082P01LogY ^ 2) = N3.frac (302652348706598252209) (1247484673485097801969329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247484673485097801969329 - (302652348706598252209 : Int) * 1) * (1247484673485097801969329 : Int) = (1247182021136391203717120 : Int) * 1 * 1247484673485097801969329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2)) = N3.frac (1247182021136391203717120) (1247484673485097801969329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4209484560862714282131237751900332144889450812481739586480342657298710077332675965322596271736082521552003861314946217815771163015807797079516952187484723033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247484673485097801969329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4208463297502716390433389430097373385811417621845985239919464921515921759889147735323283381266980806588157355660309895334850463295122398175019859261511434240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1247182021136391203717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577 : Int) * 1247484673485097801969329 * (4208463297502716390433389430097373385811417621845985239919464921515921759889147735323283381266980806588157355660309895334850463295122398175019859261511434240 : Int) = (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577 : Int) * 4209484560862714282131237751900332144889450812481739586480342657298710077332675965322596271736082521552003861314946217815771163015807797079516952187484723033 * (1247182021136391203717120 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))) = N3.frac (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577) (4208463297502716390433389430097373385811417621845985239919464921515921759889147735323283381266980806588157355660309895334850463295122398175019859261511434240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4208463297502716390433389430097373385811417621845985239919464921515921759889147735323283381266980806588157355660309895334850463295122398175019859261511434240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577 : Int) * (2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 : Int) = (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577 : Int) * 1 * 4208463297502716390433389430097373385811417621845985239919464921515921759889147735323283381266980806588157355660309895334850463295122398175019859261511434240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2)))) = N3.frac (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577) (2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G001082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G001082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G001082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G001082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134305440371 : Int) * 549755813888 - (567152720185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G001082P01LogUp - q11EdgeS000G001082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134305440370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567152720185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134305440370 : Int) = (1 : Int) * 1099511627776 * (567152720185 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G001082P01LogUp - q11EdgeS000G001082P01LogDown) / q11EdgeS000G001082P01LogDown) = N3.frac (1) (1134305440370) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13491266241857711938455930386257317023576861940253108965322267556326318106839824516262933786843841002531675176310618882070852196077384 : Int) * 2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 - (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577 : Int) * 433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715) * (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 : Int) = (1009563881952555960733858940395450764413284235054467398860925752968608358590671213681957352576199712281978547342459658087110383701496617818251315702466749759 : Int) * 433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 * 2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) = N3.frac (1009563881952555960733858940395450764413284235054467398860925752968608358590671213681957352576199712281978547342459658087110383701496617818251315702466749759) (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G001082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1009563881952555960733858940395450764413284235054467398860925752968608358590671213681957352576199712281978547342459658087110383701496617818251315702466749759 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648) * (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 : Int) = (21902401307546823555126845100055697762004975625477487185514633269147912569589695820889218495676248853049626478940298587363948920908184733954170486151596621251097272880002891 : Int) * 32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) + ((q11EdgeS000G001082P01LogK : Rat) * L2.lo)) = N3.frac (21902401307546823555126845100055697762004975625477487185514633269147912569589695820889218495676248853049626478940298587363948920908184733954170486151596621251097272880002891) (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (162025836953854581031685493058748875353739578441070431736899399478362987755732187809946410178778761053644058192921930970391742836862212329738264581568190218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13491266241857711938455930386257317023576861940253108965322267556326318106839824516262933786843841002531675176310618882070852196077384 : Int) * 2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 + (13370151109093082281681847659500481163208734764993368986963633470750725665165670804923760635420112809624774703244522770303441543583577 : Int) * 433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715) * (162025836953854581031685493058748875353739578441070431736899399478362987755732187809946410178778761053644058192921930970391742836862212329738264581568190218240 : Int) = (5047819409762779803671353705248054156737800179811900068403762909996850771777348467964282374633434074713850995850152987808234133811782745597883308510045619653 : Int) * 433045148203312434599560268978875316111854225830443257604136517005763304132318708786763826137928337735245914355758753023901515214911715 * 2104231648751358195216694715048686692905708810922992619959732460757960879944573867661641690633490403294078677830154947667425231647561199087509929630755717120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) = N3.frac (5047819409762779803671353705248054156737800179811900068403762909996850771777348467964282374633434074713850995850152987808234133811782745597883308510045619653) (162025836953854581031685493058748875353739578441070431736899399478362987755732187809946410178778761053644058192921930970391742836862212329738264581568190218240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (162025836953854581031685493058748875353739578441070431736899399478362987755732187809946410178778761053644058192921930970391742836862212329738264581568190218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134305440370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5047819409762779803671353705248054156737800179811900068403762909996850771777348467964282374633434074713850995850152987808234133811782745597883308510045619653 : Int) * 1134305440370 + (1 : Int) * 162025836953854581031685493058748875353739578441070431736899399478362987755732187809946410178778761053644058192921930970391742836862212329738264581568190218240) * (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 : Int) = (1009563881981124251282362134055310674592286811732933497628699880292005848254105488558850108373928007456381445696973684798904054336168744153272286315676031681 : Int) * 162025836953854581031685493058748875353739578441070431736899399478362987755732187809946410178778761053644058192921930970391742836862212329738264581568190218240 * 1134305440370 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) + ((q11EdgeS000G001082P01LogUp - q11EdgeS000G001082P01LogDown) / q11EdgeS000G001082P01LogDown)) = N3.frac (1009563881981124251282362134055310674592286811732933497628699880292005848254105488558850108373928007456381445696973684798904054336168744153272286315676031681) (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G001082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1009563881981124251282362134055310674592286811732933497628699880292005848254105488558850108373928007456381445696973684798904054336168744153272286315676031681 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648) * (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 : Int) = (21902401307560445977637618533951477248943298061763443400852992128543810273884946730059482716343144323811107507700267121420255423208371319725339036522744810249269701884971189 : Int) * 32405167390770916206337098611749775070747915688214086347379879895672597551146437561989282035755752210728811638584386194078348567372442465947652916313638043648 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) + ((q11EdgeS000G001082P01LogUp - q11EdgeS000G001082P01LogDown) / q11EdgeS000G001082P01LogDown)) + ((q11EdgeS000G001082P01LogK : Rat) * L2.hi)) = N3.frac (21902401307560445977637618533951477248943298061763443400852992128543810273884946730059482716343144323811107507700267121420255423208371319725339036522744810249269701884971189) (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558501405994 : Int) * 15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 ≤ (21902401307546823555126845100055697762004975625477487185514633269147912569589695820889218495676248853049626478940298587363948920908184733954170486151596621251097272880002891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5874348309269539640632443230142079771252198891781138960319234317149615113920290893712043231666262765339993080017917566053385483963408065989661629077860130406438202995900416 rfl
  have hInt114 : (21902401307546823555126845100055697762004975625477487185514633269147912569589695820889218495676248853049626478940298587363948920908184733954170486151596621251097272880002891 : Int) * 1099511627776 < ((1558501405994 : Int)+1) * 15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9577639620442239098503822816262651536134159220656150443300474647995780904654632412747994970503037414489037738246274153992824121908003479738856340203163869593561797004099583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) + ((q11EdgeS000G001082P01LogK : Rat) * L2.lo))) = N3.frac (1558501405994) 1099511627776 := root129_rdn_cert (1558501405994 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558501405996 : Int)-1) * 15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 < (21902401307560445977637618533951477248943298061763443400852992128543810273884946730059482716343144323811107507700267121420255423208371319725339036522744810249269701884971189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5400372328630684100981814003642380899379606914687177663513722218457053143486506388722304362894782757927035928543780228458416987869369588500537891291898234782927528252145663 rfl
  have hInt118 : (21902401307560445977637618533951477248943298061763443400852992128543810273884946730059482716343144323811107507700267121420255423208371319725339036522744810249269701884971189 : Int) * 1099511627776 ≤ (1558501405996 : Int) * 15451987929711778739136266046404731307386358112437289403619708965145396018574923306460038202169300179829030818264191720046209605871411545728517969281024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10051615601081094638154452042762350408006751197750111740105986746688342875088416917737733839274517421901994889720411491587792618002041957227980077989125765217072471747854336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) + ((q11EdgeS000G001082P01LogUp - q11EdgeS000G001082P01LogDown) / q11EdgeS000G001082P01LogDown)) + ((q11EdgeS000G001082P01LogK : Rat) * L2.hi))) = N3.frac (1558501405996) 1099511627776 := root129_rup_cert (1558501405996 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G001082P01LogPositive.lo = N3.frac (779250702997) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G001082P01LogPositive.hi = N3.frac (389625351499) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558501405994 : Int) * 549755813888 = (779250702997 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) + ((q11EdgeS000G001082P01LogK : Rat) * L2.lo))) = q11EdgeS000G001082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558501405996 : Int) * 274877906944 = (389625351499 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P01LogY * q11EdgeS000G001082P01LogP6) / ((1 : Rat) - (q11EdgeS000G001082P01LogY ^ 2))))) + ((q11EdgeS000G001082P01LogUp - q11EdgeS000G001082P01LogDown) / q11EdgeS000G001082P01LogDown)) + ((q11EdgeS000G001082P01LogK : Rat) * L2.hi))) = q11EdgeS000G001082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G001082P01LogValue : QI := ⟨((779250702997 : Rat) / 549755813888), ((389625351499 : Rat) / 274877906944)⟩
theorem q11EdgeS000G001082P01LogValue_exact : logI q11EdgeS000G001082P01LogArgument = q11EdgeS000G001082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P01LogArgument q11EdgeS000G001082P01LogK q11EdgeS000G001082P01LogPositive q11EdgeS000G001082P01LogValue q11EdgeS000G001082P01LogK_exact q11EdgeS000G001082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P01LogArgument = N3.frac (1611949248778416067275291229184501297907569) (390626034077275139338180998268027506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390626034077275139338180998268027506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390626034077275139338180998268027506249999 rfl
  have hInt7 : (0 : Int) * 390626034077275139338180998268027506250000 < (1611949248778416067275291229184501297907569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611949248778416067275291229184501297907568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P01LogPositive.lo = N3.frac (779250702997) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G001082P01LogPositive.hi = N3.frac (389625351499) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G001082P01LogValue.lo = N3.frac (779250702997) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G001082P01LogValue.hi = N3.frac (389625351499) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (779250702997 : Int) * 549755813888 = (779250702997 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G001082P01LogPositive.lo = q11EdgeS000G001082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (389625351499 : Int) * 274877906944 = (389625351499 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G001082P01LogPositive.hi = q11EdgeS000G001082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P01AtanMagnitude : Rat := ((1269624565522379618663 : Rat) / 1646633087500000000)
def q11EdgeS000G001082P01AtanReduced : Rat := ((1646633087500000000 : Rat) / 1269624565522379618663)
def q11EdgeS000G001082P01AtanRatio : Rat := ((1646633087500000000 : Rat) / 1269624565522379618663)
def q11EdgeS000G001082P01AtanDown : Rat := ((713002991 : Rat) / 549755813888)
def q11EdgeS000G001082P01AtanUp : Rat := ((1426005983 : Rat) / 1099511627776)
def q11EdgeS000G001082P01AtanIndex : Nat := 0
theorem q11EdgeS000G001082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P01AtanArgument = q11EdgeS000G001082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P01AtanArgument = N3.frac (1269624565522379618663) (1646633087500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt5 : (0 : Int) * 1646633087500000000 ≤ (1269624565522379618663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269624565522379618663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P01AtanMagnitude = N3.frac (1269624565522379618663) (1646633087500000000) := rfl
  have hInt8 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269624565522379618663 : Int) * 1646633087500000000 = (1269624565522379618663 : Int) * 1646633087500000000 := rfl
  have hBridge11 : q11EdgeS000G001082P01AtanArgument = q11EdgeS000G001082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P01AtanMagnitude = q11EdgeS000G001082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P01AtanMagnitude = N3.frac (1269624565522379618663) (1646633087500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt5 : (1 : Int) * 1646633087500000000 < (1269624565522379618663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267977932434879618662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1646633087500000000 * (1269624565522379618663 : Int) = (1646633087500000000 : Int) * 1 * (1269624565522379618663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P01AtanMagnitude) = N3.frac (1646633087500000000) (1269624565522379618663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P01AtanReduced = N3.frac (1646633087500000000) (1269624565522379618663) := rfl
  have hInt14 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1646633087500000000 : Int) * 1269624565522379618663 = (1646633087500000000 : Int) * 1269624565522379618663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P01AtanMagnitude) = q11EdgeS000G001082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P01AtanIndex_exact : atIdx q11EdgeS000G001082P01AtanReduced = q11EdgeS000G001082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P01AtanReduced = N3.frac (1646633087500000000) (1269624565522379618663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269624565522379618663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269624565522379618662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1646633087500000000 : Int) * 8 < (1 : Int) * 1269624565522379618663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256451500822379618662 rfl
  have hBridge13 : q11EdgeS000G001082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P01AtanIndex]
theorem q11EdgeS000G001082P01AtanRatio_exact : (q11EdgeS000G001082P01AtanReduced - (q11EdgeS000G001082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P01AtanReduced * ((q11EdgeS000G001082P01AtanIndex : Rat) / 4)) = q11EdgeS000G001082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P01AtanReduced = N3.frac (1646633087500000000) (1269624565522379618663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1646633087500000000 : Int) * 1 - (0 : Int) * 1269624565522379618663) * (1269624565522379618663 : Int) = (1646633087500000000 : Int) * 1269624565522379618663 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P01AtanReduced - ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1646633087500000000) (1269624565522379618663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1646633087500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269624565522379618663 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P01AtanReduced * ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P01AtanReduced * ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1646633087500000000 : Int) * 1 * (1269624565522379618663 : Int) = (1646633087500000000 : Int) * 1269624565522379618663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P01AtanReduced - ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P01AtanReduced * ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1646633087500000000) (1269624565522379618663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P01AtanRatio = N3.frac (1646633087500000000) (1269624565522379618663) := rfl
  have hInt35 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269624565522379618663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1646633087500000000 : Int) * 1269624565522379618663 = (1646633087500000000 : Int) * 1269624565522379618663 := rfl
  have hBridge38 : ((q11EdgeS000G001082P01AtanReduced - ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P01AtanReduced * ((q11EdgeS000G001082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P01AtanDown_exact : rdn q11EdgeS000G001082P01AtanRatio = q11EdgeS000G001082P01AtanDown := by
  have hBridge1 : q11EdgeS000G001082P01AtanRatio = N3.frac (1646633087500000000) (1269624565522379618663) := rfl
  have hInt2 : 0 < (1269624565522379618663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1426005982 : Int) * 1269624565522379618663 ≤ (1646633087500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057881347311683157934 rfl
  have hInt4 : (1646633087500000000 : Int) * 1099511627776 < ((1426005982 : Int)+1) * 1269624565522379618663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211743218210696460728 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P01AtanRatio) = N3.frac (1426005982) 1099511627776 := root129_rdn_cert (1426005982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1426005982 : Int) * 549755813888 = (713002991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P01AtanRatio) = q11EdgeS000G001082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P01AtanUp_exact : rup q11EdgeS000G001082P01AtanRatio = q11EdgeS000G001082P01AtanUp := by
  have hBridge1 : q11EdgeS000G001082P01AtanRatio = N3.frac (1646633087500000000) (1269624565522379618663) := rfl
  have hInt2 : 0 < (1269624565522379618663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1426005983 : Int)-1) * 1269624565522379618663 < (1646633087500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057881347311683157933 rfl
  have hInt4 : (1646633087500000000 : Int) * 1099511627776 ≤ (1426005983 : Int) * 1269624565522379618663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211743218210696460729 rfl
  have hBridge5 : (rup q11EdgeS000G001082P01AtanRatio) = N3.frac (1426005983) 1099511627776 := root129_rup_cert (1426005983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P01AtanUp = N3.frac (1426005983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1426005983 : Int) * 1099511627776 = (1426005983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P01AtanRatio) = q11EdgeS000G001082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P01AtanH0 : Rat := ((8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G001082P01AtanH1 : Rat := ((9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G001082P01AtanH2 : Rat := ((19131617887131145201328692000275519357946850278557368966183900449493316517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G001082P01AtanH3 : Rat := ((9043029550229093007222200807985488373796299246079 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G001082P01AtanH4 : Rat := ((3324541428580843655927255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G001082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P01AtanP1 : Rat := ((508373265174946081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G001082P01AtanP2 : Rat := ((258443376744636045824455061257258561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G001082P01AtanP3 : Rat := ((131385703298509353774348450325452366532343983050649441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G001082P01AtanP4 : Rat := ((66792978983169883702808579524305351888885504843572456270236409207790721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G001082P01AtanP5 : Rat := ((33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G001082P01AtanP6 : Rat := ((17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G001082P01AtanH6_exact : hsum (-q11EdgeS000G001082P01AtanDown ^ 2) 6 0 = q11EdgeS000G001082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge8 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (-508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P01AtanH5_exact : hsum (-q11EdgeS000G001082P01AtanDown ^ 2) 5 1 = q11EdgeS000G001082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge8 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (-508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-508373265174946081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH6)) = q11EdgeS000G001082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P01AtanDown ^ 2) 5 0 q11EdgeS000G001082P01AtanH6 q11EdgeS000G001082P01AtanH5 q11EdgeS000G001082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f01a3424519e25e5 : q11EdgeS000G001082P01AtanH4 = N3.frac (3324541428580843655927255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanH4_exact : hsum (-q11EdgeS000G001082P01AtanDown ^ 2) 4 2 = q11EdgeS000G001082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge8 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (-508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P01AtanH4 = N3.frac (3324541428580843655927255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f01a3424519e25e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-508373265174946081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-508373265174946081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH5) = N3.frac (-508373265174946081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-508373265174946081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324541428580843655927255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH5)) = N3.frac (3324541428580843655927255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324541428580843655927255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324541428580843655927255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH5)) = q11EdgeS000G001082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P01AtanDown ^ 2) 4 1 q11EdgeS000G001082P01AtanH5 q11EdgeS000G001082P01AtanH4 q11EdgeS000G001082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ea3a5db369c0826 : q11EdgeS000G001082P01AtanH3 = N3.frac (9043029550229093007222200807985488373796299246079) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanH3_exact : hsum (-q11EdgeS000G001082P01AtanDown ^ 2) 3 3 = q11EdgeS000G001082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge8 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (-508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P01AtanH3 = N3.frac (9043029550229093007222200807985488373796299246079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ea3a5db369c0826
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P01AtanH4 = N3.frac (3324541428580843655927255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f01a3424519e25e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-508373265174946081 : Int) * (3324541428580843655927255 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1690107981257023299870635216115760683337655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH4) = N3.frac (-1690107981257023299870635216115760683337655) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1690107981257023299870635216115760683337655 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043029550229093007222200807985488373796299246079 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH4)) = N3.frac (9043029550229093007222200807985488373796299246079) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043029550229093007222200807985488373796299246079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043029550229093007222200807985488373796299246079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH4)) = q11EdgeS000G001082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P01AtanDown ^ 2) 3 2 q11EdgeS000G001082P01AtanH4 q11EdgeS000G001082P01AtanH3 q11EdgeS000G001082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_276335d1db806fe4 : q11EdgeS000G001082P01AtanH2 = N3.frac (19131617887131145201328692000275519357946850278557368966183900449493316517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanH2_exact : hsum (-q11EdgeS000G001082P01AtanDown ^ 2) 2 4 = q11EdgeS000G001082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge8 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (-508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P01AtanH2 = N3.frac (19131617887131145201328692000275519357946850278557368966183900449493316517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_276335d1db806fe4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P01AtanH3 = N3.frac (9043029550229093007222200807985488373796299246079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6ea3a5db369c0826
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-508373265174946081 : Int) * (9043029550229093007222200807985488373796299246079 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4597234459523488090249991279039249524758459788512945323339775666399 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH3) = N3.frac (-4597234459523488090249991279039249524758459788512945323339775666399) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4597234459523488090249991279039249524758459788512945323339775666399 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131617887131145201328692000275519357946850278557368966183900449493316517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH3)) = N3.frac (19131617887131145201328692000275519357946850278557368966183900449493316517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131617887131145201328692000275519357946850278557368966183900449493316517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131617887131145201328692000275519357946850278557368966183900449493316517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH3)) = q11EdgeS000G001082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P01AtanDown ^ 2) 2 3 q11EdgeS000G001082P01AtanH3 q11EdgeS000G001082P01AtanH2 q11EdgeS000G001082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09bd9c28b3bec69d : q11EdgeS000G001082P01AtanH1 = N3.frac (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanH1_exact : hsum (-q11EdgeS000G001082P01AtanDown ^ 2) 1 5 = q11EdgeS000G001082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge8 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (-508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P01AtanH1 = N3.frac (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_09bd9c28b3bec69d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P01AtanH2 = N3.frac (19131617887131145201328692000275519357946850278557368966183900449493316517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_276335d1db806fe4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-508373265174946081 : Int) * (19131617887131145201328692000275519357946850278557368966183900449493316517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-9726003053360263341731643676373857333874397004488806813675954096248779822358712165341719877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH2) = N3.frac (-9726003053360263341731643676373857333874397004488806813675954096248779822358712165341719877) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-9726003053360263341731643676373857333874397004488806813675954096248779822358712165341719877 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH2)) = N3.frac (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH2)) = q11EdgeS000G001082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P01AtanDown ^ 2) 1 4 q11EdgeS000G001082P01AtanH2 q11EdgeS000G001082P01AtanH1 q11EdgeS000G001082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea178c970406474e : q11EdgeS000G001082P01AtanH0 = N3.frac (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanH0_exact : hsum (-q11EdgeS000G001082P01AtanDown ^ 2) 0 6 = q11EdgeS000G001082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge8 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (-508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P01AtanH0 = N3.frac (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea178c970406474e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P01AtanH1 = N3.frac (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_09bd9c28b3bec69d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-508373265174946081 : Int) * (9636963033718240175542322606738482580697836919829300000602690453087559154644551997836745636451003 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4899174363821595763585500666198834780381587052751017298272138937499190111151073637563276636199358534525748723369243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH1) = N3.frac (-4899174363821595763585500666198834780381587052751017298272138937499190111151073637563276636199358534525748723369243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4899174363821595763585500666198834780381587052751017298272138937499190111151073637563276636199358534525748723369243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH1)) = N3.frac (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P01AtanDown ^ 2)) * q11EdgeS000G001082P01AtanH1)) = q11EdgeS000G001082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P01AtanDown ^ 2) 0 5 q11EdgeS000G001082P01AtanH1 q11EdgeS000G001082P01AtanH0 q11EdgeS000G001082P01AtanH1_exact hBridge33
theorem q11EdgeS000G001082P01AtanP0_exact : (q11EdgeS000G001082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d82774c73b1eb496 : q11EdgeS000G001082P01AtanP1 = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanP1_exact : (q11EdgeS000G001082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P01AtanP1 = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d82774c73b1eb496
  have hBridge2 : q11EdgeS000G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge10 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (508373265174946081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01AtanP0 * (q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (508373265174946081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (508373265174946081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P01AtanP0 * (q11EdgeS000G001082P01AtanDown ^ 2)) = q11EdgeS000G001082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01AtanDown ^ 2) 0 q11EdgeS000G001082P01AtanP0 q11EdgeS000G001082P01AtanP1 q11EdgeS000G001082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d4bfc81e0fd91aa : q11EdgeS000G001082P01AtanP2 = N3.frac (258443376744636045824455061257258561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanP2_exact : (q11EdgeS000G001082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P01AtanP2 = N3.frac (258443376744636045824455061257258561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d4bfc81e0fd91aa
  have hBridge2 : q11EdgeS000G001082P01AtanP1 = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d82774c73b1eb496
  have hBridge3 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge10 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (508373265174946081 : Int) * (508373265174946081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (258443376744636045824455061257258561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01AtanP1 * (q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (258443376744636045824455061257258561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258443376744636045824455061257258561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (258443376744636045824455061257258561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P01AtanP1 * (q11EdgeS000G001082P01AtanDown ^ 2)) = q11EdgeS000G001082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01AtanDown ^ 2) 1 q11EdgeS000G001082P01AtanP1 q11EdgeS000G001082P01AtanP2 q11EdgeS000G001082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f0e9b23d688f1b3 : q11EdgeS000G001082P01AtanP3 = N3.frac (131385703298509353774348450325452366532343983050649441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanP3_exact : (q11EdgeS000G001082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P01AtanP3 = N3.frac (131385703298509353774348450325452366532343983050649441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f0e9b23d688f1b3
  have hBridge2 : q11EdgeS000G001082P01AtanP2 = N3.frac (258443376744636045824455061257258561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d4bfc81e0fd91aa
  have hBridge3 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge10 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258443376744636045824455061257258561 : Int) * (508373265174946081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (131385703298509353774348450325452366532343983050649441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01AtanP2 * (q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (131385703298509353774348450325452366532343983050649441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131385703298509353774348450325452366532343983050649441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (131385703298509353774348450325452366532343983050649441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P01AtanP2 * (q11EdgeS000G001082P01AtanDown ^ 2)) = q11EdgeS000G001082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01AtanDown ^ 2) 2 q11EdgeS000G001082P01AtanP2 q11EdgeS000G001082P01AtanP3 q11EdgeS000G001082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_240d0b8b7e0c1024 : q11EdgeS000G001082P01AtanP4 = N3.frac (66792978983169883702808579524305351888885504843572456270236409207790721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanP4_exact : (q11EdgeS000G001082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P01AtanP4 = N3.frac (66792978983169883702808579524305351888885504843572456270236409207790721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_240d0b8b7e0c1024
  have hBridge2 : q11EdgeS000G001082P01AtanP3 = N3.frac (131385703298509353774348450325452366532343983050649441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f0e9b23d688f1b3
  have hBridge3 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge10 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131385703298509353774348450325452366532343983050649441 : Int) * (508373265174946081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (66792978983169883702808579524305351888885504843572456270236409207790721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01AtanP3 * (q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (66792978983169883702808579524305351888885504843572456270236409207790721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66792978983169883702808579524305351888885504843572456270236409207790721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (66792978983169883702808579524305351888885504843572456270236409207790721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P01AtanP3 * (q11EdgeS000G001082P01AtanDown ^ 2)) = q11EdgeS000G001082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01AtanDown ^ 2) 3 q11EdgeS000G001082P01AtanP3 q11EdgeS000G001082P01AtanP4 q11EdgeS000G001082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2869dddc1c7b62d1 : q11EdgeS000G001082P01AtanP5 = N3.frac (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanP5_exact : (q11EdgeS000G001082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P01AtanP5 = N3.frac (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2869dddc1c7b62d1
  have hBridge2 : q11EdgeS000G001082P01AtanP4 = N3.frac (66792978983169883702808579524305351888885504843572456270236409207790721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_240d0b8b7e0c1024
  have hBridge3 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge10 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66792978983169883702808579524305351888885504843572456270236409207790721 : Int) * (508373265174946081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01AtanP4 * (q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P01AtanP4 * (q11EdgeS000G001082P01AtanDown ^ 2)) = q11EdgeS000G001082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01AtanDown ^ 2) 4 q11EdgeS000G001082P01AtanP4 q11EdgeS000G001082P01AtanP5 q11EdgeS000G001082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_efc1d7d281b939b2 : q11EdgeS000G001082P01AtanP6 = N3.frac (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanP6_exact : (q11EdgeS000G001082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P01AtanP6 = N3.frac (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efc1d7d281b939b2
  have hBridge2 : q11EdgeS000G001082P01AtanP5 = N3.frac (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2869dddc1c7b62d1
  have hBridge3 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (713002991 : Int) * (713002991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (508373265174946081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P01AtanDown ^ 2) = (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanDown) := pow_two q11EdgeS000G001082P01AtanDown
  have hBridge10 : (q11EdgeS000G001082P01AtanDown ^ 2) = N3.frac (508373265174946081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33955764816435623739088023353815388277680706868786710388259324934862369005889366307114401 : Int) * (508373265174946081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P01AtanP5 * (q11EdgeS000G001082P01AtanDown ^ 2)) = N3.frac (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P01AtanP5 * (q11EdgeS000G001082P01AtanDown ^ 2)) = q11EdgeS000G001082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P01AtanDown ^ 2) 5 q11EdgeS000G001082P01AtanP5 q11EdgeS000G001082P01AtanP6 q11EdgeS000G001082P01AtanP5_exact hBridge19
def q11EdgeS000G001082P01AtanSeries : QI := ⟨((24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Rat) / (45045 * 2 ^ 507)), ((24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G001082P01AtanShifted : QI := ⟨((24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Rat) / (45045 * 2 ^ 507)), ((24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G001082P01AtanPositive : QI := ⟨((564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G001082P01AtanValue : QI := ⟨((1725682820995 : Rat) / 1099511627776), ((1725682820997 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95d0f2b13b04d55a : q11EdgeS000G001082P01AtanSeries.lo = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04d4c1690713297f : q11EdgeS000G001082P01AtanSeries.hi = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanSeries_exact : atser q11EdgeS000G001082P01AtanRatio = q11EdgeS000G001082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P01AtanRatio q11EdgeS000G001082P01AtanDown q11EdgeS000G001082P01AtanUp q11EdgeS000G001082P01AtanH0 q11EdgeS000G001082P01AtanP6 q11EdgeS000G001082P01AtanSeries
    q11EdgeS000G001082P01AtanDown_exact q11EdgeS000G001082P01AtanUp_exact q11EdgeS000G001082P01AtanH0_exact q11EdgeS000G001082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P01AtanDown = N3.frac (713002991) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082P01AtanUp = N3.frac (1426005983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P01AtanH0 = N3.frac (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea178c970406474e
  have hBridge7 : q11EdgeS000G001082P01AtanP6 = N3.frac (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efc1d7d281b939b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (713002991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713002991 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (713002991 : Int) * (8737783994938075888519236347107181598579702599031364702066915273186593760857110274113590121406642693146743297381716146917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (6230066123102776968299198076523334677367489304999836735385534471925623452593058349059819630310989367481923172942366081464816428747 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanH0) = N3.frac (6230066123102776968299198076523334677367489304999836735385534471925623452593058349059819630310989367481923172942366081464816428747) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (713002991 : Int) * (17262203031243931684544783316719395345753746155066605984692826891139852166218533110284951319892371873612481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (12308002392526189741680098978267829189233900158017239871304485789627945993811643267265703153372658943969972927930671 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanP6) = N3.frac (12308002392526189741680098978267829189233900158017239871304485789627945993811643267265703153372658943969972927930671) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12308002392526189741680098978267829189233900158017239871304485789627945993811643267265703153372658943969972927930671 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (12308002392526189741680098978267829189233900158017239871304485789627945993811643267265703153372658943969972927930671 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanP6) / (13 : Rat)) = N3.frac (12308002392526189741680098978267829189233900158017239871304485789627945993811643267265703153372658943969972927930671) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((6230066123102776968299198076523334677367489304999836735385534471925623452593058349059819630310989367481923172942366081464816428747 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (12308002392526189741680098978267829189233900158017239871304485789627945993811643267265703153372658943969972927930671 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanH0) - ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanP6) / (13 : Rat))) = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((6230066123102776968299198076523334677367489304999836735385534471925623452593058349059819630310989367481923172942366081464816428747 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (12308002392526189741680098978267829189233900158017239871304485789627945993811643267265703153372658943969972927930671 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (24477985330907419568344783706999247959607041376599776034655614985251037943154702748057267920452598523043066494342979637967657295765311837155620377215509799 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanH0) + ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanP6) / (13 : Rat))) = N3.frac (24477985330907419568344783706999247959607041376599776034655614985251037943154702748057267920452598523043066494342979637967657295765311837155620377215509799) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1426005983 : Int) * 549755813888 - (713002991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G001082P01AtanUp - q11EdgeS000G001082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((24477985330907419568344783706999247959607041376599776034655614985251037943154702748057267920452598523043066494342979637967657295765311837155620377215509799 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanH0) + ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P01AtanUp - q11EdgeS000G001082P01AtanDown)) = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P01AtanSeries.lo = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95d0f2b13b04d55a
  have hBridge52 : q11EdgeS000G001082P01AtanSeries.hi = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04d4c1690713297f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanH0) - ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanP6) / (13 : Rat))) = q11EdgeS000G001082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanH0) + ((q11EdgeS000G001082P01AtanDown * q11EdgeS000G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P01AtanUp - q11EdgeS000G001082P01AtanDown)) = q11EdgeS000G001082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a71b076f6829dd61 : q11EdgeS000G001082P01AtanShifted.lo = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a1be7686a8b0ff9 : q11EdgeS000G001082P01AtanShifted.hi = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanShifted_exact : atanS q11EdgeS000G001082P01AtanReduced = q11EdgeS000G001082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P01AtanReduced q11EdgeS000G001082P01AtanRatio q11EdgeS000G001082P01AtanIndex q11EdgeS000G001082P01AtanSeries q11EdgeS000G001082P01AtanShifted
    q11EdgeS000G001082P01AtanIndex_exact q11EdgeS000G001082P01AtanRatio_exact q11EdgeS000G001082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P01AtanSeries.lo = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95d0f2b13b04d55a
  have hBridge5 : q11EdgeS000G001082P01AtanSeries.hi = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04d4c1690713297f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P01AtanSeries.lo) = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P01AtanSeries.hi) = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P01AtanShifted.lo = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a71b076f6829dd61
  have hBridge17 : q11EdgeS000G001082P01AtanShifted.hi = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a1be7686a8b0ff9
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P01AtanSeries.lo) = q11EdgeS000G001082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P01AtanSeries.hi) = q11EdgeS000G001082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d0a4775ea328c938 : q11EdgeS000G001082P01AtanPositive.lo = N3.frac (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d04334a7bf661bbe : q11EdgeS000G001082P01AtanPositive.hi = N3.frac (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P01AtanPositive_exact : atanP q11EdgeS000G001082P01AtanMagnitude = q11EdgeS000G001082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P01AtanMagnitude q11EdgeS000G001082P01AtanReduced q11EdgeS000G001082P01AtanShifted q11EdgeS000G001082P01AtanPositive
    q11EdgeS000G001082P01AtanReduced_exact q11EdgeS000G001082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P01AtanMagnitude = N3.frac (1269624565522379618663) (1646633087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt7 : (1 : Int) * 1646633087500000000 < (1269624565522379618663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267977932434879618662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P01AtanShifted.lo = N3.frac (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a71b076f6829dd61
  have hBridge24 : q11EdgeS000G001082P01AtanShifted.hi = N3.frac (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a1be7686a8b0ff9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (24477985348072844794050822532998277160782966210882686598174123956253323739825219102444028462239608827302709541327159827465186754789415116510300652071691559 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P01AtanShifted.hi) = N3.frac (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (24477985330907419568344783706999247874312584796393281124812529065854981661763774652997795612312512000921400757228291795816334442892785355443707986655959769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P01AtanShifted.lo) = N3.frac (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P01AtanPositive.lo = N3.frac (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0a4775ea328c938
  have hBridge46 : q11EdgeS000G001082P01AtanPositive.hi = N3.frac (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d04334a7bf661bbe
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P01AtanShifted.hi) = q11EdgeS000G001082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P01AtanShifted.lo) = q11EdgeS000G001082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P01AtanValue_exact : atanI q11EdgeS000G001082P01AtanArgument = q11EdgeS000G001082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P01AtanArgument q11EdgeS000G001082P01AtanMagnitude q11EdgeS000G001082P01AtanPositive q11EdgeS000G001082P01AtanValue
    q11EdgeS000G001082P01AtanMagnitude_exact q11EdgeS000G001082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P01AtanArgument = N3.frac (1269624565522379618663) (1646633087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt7 : (0 : Int) * 1646633087500000000 ≤ (1269624565522379618663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269624565522379618663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P01AtanPositive.lo = N3.frac (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0a4775ea328c938
  have hBridge10 : q11EdgeS000G001082P01AtanPositive.hi = N3.frac (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d04334a7bf661bbe
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725682820995 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130685153351488978143106216083692903728731673544581143448235386028211751218243211974716902851136322250934689952901936534571547560191091682393681971866705742201263275114496 rfl
  have hInt13 : (564996326963069214354922275946325526193788357460441270971263642390912945434886796879512244884369205495369789652555938740112842732117989864436770009623631228345121331351221 : Int) * 1099511627776 < ((1725682820995 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 229299905077909729217108944789352027451929070996458537807318470602379915918105824462580219484850867101754984574749292465941614844861172795358230931608494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P01AtanPositive.lo) = N3.frac (1725682820995) 1099511627776 := root129_rdn_cert (1725682820995 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725682820997 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130685155330527765986839431385149523355240473496424580476281398118038309304026709929666358105849751377159519073630045788472027723747920295723408428451647210190240871350271 rfl
  have hInt17 : (564996326963396618860081157362320462641479447558753513401240768037644601476625638024875405110041320413777232234147428413676234119128053675475304462270377913549737829462347 : Int) * 1099511627776 ≤ (1725682820997 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 229299903098870941373375729487895407825420271044615100779272458512553357832322326507630764230137437975530155454021183212041134681304344182028504475023552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G001082P01AtanPositive.hi) = N3.frac (1725682820997) 1099511627776 := root129_rup_cert (1725682820997 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P01AtanValue.lo = N3.frac (1725682820995) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P01AtanValue.hi = N3.frac (1725682820997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725682820995 : Int) * 1099511627776 = (1725682820995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P01AtanPositive.lo) = q11EdgeS000G001082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725682820997 : Int) * 1099511627776 = (1725682820997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P01AtanPositive.hi) = q11EdgeS000G001082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P01 : EV := ⟨⟨((-646030458575 : Rat) / 1099511627776), ((-161507614643 : Rat) / 274877906944)⟩, ⟨((779250702997 : Rat) / 1099511627776), ((389625351499 : Rat) / 549755813888)⟩, ⟨((1725682820995 : Rat) / 1099511627776), ((1725682820997 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P01AtU_exact : edge q11EdgeS000G001082P01U q11EdgeS000G001082Y = q11EdgeS000G001082P01 := by
  refine q11Edge082_exact q11EdgeS000G001082P01U q11EdgeS000G001082Y q11EdgeS000G001082P01LogArgument q11EdgeS000G001082P01AtanArgument q11EdgeS000G001082P01LogValue q11EdgeS000G001082P01AtanValue q11EdgeS000G001082P01
    q11EdgeS000G001082P01LogArgument_exact q11EdgeS000G001082P01AtanArgument_exact q11EdgeS000G001082P01LogValue_exact q11EdgeS000G001082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P01U = N3.frac (1269624565522379618663) (625000827261272622500) := rfl
  have hBridge5 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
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
  have hInt17 : 0 < (625000827261272622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625000827261272622499 rfl
  have hInt18 : (0 : Int) * 625000827261272622500 ≤ (1269624565522379618663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269624565522379618663 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P01LogValue.lo = N3.frac (779250702997) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G001082P01LogValue.hi = N3.frac (389625351499) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (779250702997 : Int) * (1099511627776 : Int) = (779250702997 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.lo) = N3.frac (779250702997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (389625351499 : Int) * (549755813888 : Int) = (389625351499 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.hi) = N3.frac (389625351499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P01AtanValue.lo = N3.frac (1725682820995) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P01AtanValue.hi = N3.frac (1725682820997) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((779250702997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320260924779 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.lo) - (1 : Rat)) = N3.frac (-320260924779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269624565522379618663 : Int) * (-320260924779 : Int) * (687195676943388457210279362560000 : Int) = (-406611137476333375893713747550477 : Int) * 625000827261272622500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.lo) - (1 : Rat))) = N3.frac (-406611137476333375893713747550477) (687195676943388457210279362560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1725682820995 : Int) * (4294972980896177857564246016 : Int) = (17759790197379416700390625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.lo) = N3.frac (17759790197379416700390625) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687195676943388457210279362560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-406611137476333375893713747550477 : Int) * 4294972980896177857564246016 + (17759790197379416700390625 : Int) * 687195676943388457210279362560000) * (687195676943388457210279362560000 : Int) = (-403769571044752669221651247550477 : Int) * 687195676943388457210279362560000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.lo)) = N3.frac (-403769571044752669221651247550477) (687195676943388457210279362560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((389625351499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160130462389 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.hi) - (1 : Rat)) = N3.frac (-160130462389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343597838471694228605139681280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269624565522379618663 : Int) * (-160130462389 : Int) * (343597838471694228605139681280000 : Int) = (-203305568737531875664095683965907 : Int) * 625000827261272622500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.hi) - (1 : Rat))) = N3.frac (-203305568737531875664095683965907) (343597838471694228605139681280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1725682820997 : Int) * (4294972980896177857564246016 : Int) = (17759790197399999613984375 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.hi) = N3.frac (17759790197399999613984375) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343597838471694228605139681280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343597838471694228605139681280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203305568737531875664095683965907 : Int) * 4294972980896177857564246016 + (17759790197399999613984375 : Int) * 343597838471694228605139681280000) * (343597838471694228605139681280000 : Int) = (-201884785521739875694976933965907 : Int) * 343597838471694228605139681280000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.hi)) = N3.frac (-201884785521739875694976933965907) (343597838471694228605139681280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687195676943388457210279362560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-646030458575 : Int) * 687195676943388457210279362560000 ≤ (-403769571044752669221651247550477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661515046699883661689386956750848 rfl
  have hInt80 : (-403769571044752669221651247550477 : Int) * 1099511627776 < ((-646030458575 : Int)+1) * 687195676943388457210279362560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25680630243504795520892405809151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.lo))) = N3.frac (-646030458575) 1099511627776 := root129_rdn_cert (-646030458575 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343597838471694228605139681280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-646030458572 : Int)-1) * 343597838471694228605139681280000 < (-201884785521739875694976933965907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343355824983894510409394755207167 rfl
  have hInt84 : (-201884785521739875694976933965907 : Int) * 1099511627776 ≤ (-646030458572 : Int) * 343597838471694228605139681280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242013487799718195744926072832 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.hi))) = N3.frac (-646030458572) 1099511627776 := root129_rup_cert (-646030458572 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P01.g.lo = N3.frac (-646030458575) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-646030458575 : Int) * 1099511627776 = (-646030458575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.lo))) = q11EdgeS000G001082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P01.g.hi = N3.frac (-161507614643) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-646030458572 : Int) * 274877906944 = (-161507614643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P01AtanValue.hi))) = q11EdgeS000G001082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P01.l.lo = N3.frac (779250702997) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779250702997 : Int) * 1099511627776 = (779250702997 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.lo) = q11EdgeS000G001082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P01.l.hi = N3.frac (389625351499) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (389625351499 : Int) * 549755813888 = (389625351499 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P01LogValue.hi) = q11EdgeS000G001082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P01.a.lo = N3.frac (1725682820995) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725682820995 : Int) * 1099511627776 = (1725682820995 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P01AtanValue.lo = q11EdgeS000G001082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P01.a.hi = N3.frac (1725682820997) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725682820997 : Int) * 1099511627776 = (1725682820997 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P01AtanValue.hi = q11EdgeS000G001082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P01_exact : edge (q11EdgeS000G001082X - pinnedEdge 1) q11EdgeS000G001082Y = q11EdgeS000G001082P01 := by
  rw [q11EdgeS000G001082P01U_exact]
  exact q11EdgeS000G001082P01AtU_exact

end Li2Lean.P0.Q11Data
end
