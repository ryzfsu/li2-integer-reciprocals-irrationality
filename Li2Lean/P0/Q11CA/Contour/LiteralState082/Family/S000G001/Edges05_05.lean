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
def q11EdgeS000G001082P05U : Rat := ((957124151891743307413 : Rat) / 625000827261272622500)
def q11EdgeS000G001082P05LogArgument : Rat := ((916089353535013763613061639041876220752569 : Rat) / 390626034077275139338180998268027506250000)
def q11EdgeS000G001082P05AtanArgument : Rat := ((957124151891743307413 : Rat) / 1646633087500000000)
theorem q11EdgeS000G001082P05U_exact : q11EdgeS000G001082X - pinnedEdge 5 = q11EdgeS000G001082P05U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (28 : Int) * 1250001654522545245000) * (625000827261272622500 : Int) = (957124151891743307413 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 5) = N3.frac (957124151891743307413) (625000827261272622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P05U = N3.frac (957124151891743307413) (625000827261272622500) := rfl
  have hInt9 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (957124151891743307413 : Int) * 625000827261272622500 = (957124151891743307413 : Int) * 625000827261272622500 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 5) = q11EdgeS000G001082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P05LogArgument_exact : q11EdgeS000G001082P05U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P05LogArgument := by
  have hBridge1 : q11EdgeS000G001082P05U = N3.frac (957124151891743307413) (625000827261272622500) := rfl
  have hInt2 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957124151891743307413 : Int) * (957124151891743307413 : Int) * (390626034077275139338180998268027506250000 : Int) = (916086642134488913830405389041876220752569 : Int) * 625000827261272622500 * 625000827261272622500 := rfl
  have hBridge6 : (q11EdgeS000G001082P05U * q11EdgeS000G001082P05U) = N3.frac (916086642134488913830405389041876220752569) (390626034077275139338180998268027506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05U ^ 2) = (q11EdgeS000G001082P05U * q11EdgeS000G001082P05U) := pow_two q11EdgeS000G001082P05U
  have hBridge8 : (q11EdgeS000G001082P05U ^ 2) = N3.frac (916086642134488913830405389041876220752569) (390626034077275139338180998268027506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((916086642134488913830405389041876220752569 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 390626034077275139338180998268027506250000) * (390626034077275139338180998268027506250000 : Int) = (916089353535013763613061639041876220752569 : Int) * 390626034077275139338180998268027506250000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P05U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (916089353535013763613061639041876220752569) (390626034077275139338180998268027506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P05LogArgument = N3.frac (916089353535013763613061639041876220752569) (390626034077275139338180998268027506250000) := rfl
  have hInt23 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916089353535013763613061639041876220752569 : Int) * 390626034077275139338180998268027506250000 = (916089353535013763613061639041876220752569 : Int) * 390626034077275139338180998268027506250000 := rfl
  have hBridge26 : ((q11EdgeS000G001082P05U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P05AtanArgument_exact : q11EdgeS000G001082P05U / q11EdgeS000G001082Y = q11EdgeS000G001082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P05U = N3.frac (957124151891743307413) (625000827261272622500) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (957124151891743307413 : Int) * 250000330904509049 * (1646633087500000000 : Int) = (957124151891743307413 : Int) * 625000827261272622500 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P05U / q11EdgeS000G001082Y) = N3.frac (957124151891743307413) (1646633087500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P05AtanArgument = N3.frac (957124151891743307413) (1646633087500000000) := rfl
  have hInt10 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957124151891743307413 : Int) * 1646633087500000000 = (957124151891743307413 : Int) * 1646633087500000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P05U / q11EdgeS000G001082Y) = q11EdgeS000G001082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P05LogK : Int := 1
def q11EdgeS000G001082P05LogDown : Rat := ((644638867115 : Rat) / 549755813888)
def q11EdgeS000G001082P05LogUp : Rat := ((1289277734231 : Rat) / 1099511627776)
def q11EdgeS000G001082P05LogY : Rat := ((94883053227 : Rat) / 1194394681003)
theorem q11EdgeS000G001082P05LogK_exact : logRed q11EdgeS000G001082P05LogArgument = q11EdgeS000G001082P05LogK := by
  have hBridge1 : q11EdgeS000G001082P05LogArgument = N3.frac (916089353535013763613061639041876220752569) (390626034077275139338180998268027506250000) := rfl
  have hInt2 : (390626034077275139338180998268027506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (102709423433666171438468199353246010589529 : Int) * 916089353535013763613061639041876220752569 + (-240872346200785461435595124374171438660197 : Int) * 390626034077275139338180998268027506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P05LogArgument.num = (916089353535013763613061639041876220752569 : Int) ∧ q11EdgeS000G001082P05LogArgument.den = (390626034077275139338180998268027506250000 : Nat) := N3.canonical hInt2 (102709423433666171438468199353246010589529) (-240872346200785461435595124374171438660197) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916089353535013763613061639041876220752569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916089353535013763613061639041876220752569 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916089353535013763613061639041876220752569 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390626034077275139338180998268027506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390626034077275139338180998268027506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390626034077275139338180998268027506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781252068154550278676361996536055012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916089353535013763613061639041876220752569 : Int) * 1 * (781252068154550278676361996536055012500000 : Int) = (916089353535013763613061639041876220752569 : Int) * 390626034077275139338180998268027506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P05LogArgument / pow2z (1 : Int)) = N3.frac (916089353535013763613061639041876220752569) (781252068154550278676361996536055012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781252068154550278676361996536055012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781252068154550278676361996536055012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916089353535013763613061639041876220752569 : Int) * 3 ≤ (4 : Int) * 781252068154550278676361996536055012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376740212013159823866263069018591387742293 rfl
  have hBridge42 : (q11EdgeS000G001082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781252068154550278676361996536055012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781252068154550278676361996536055012499999 rfl
  have hInt45 : (2 : Int) * 781252068154550278676361996536055012500000 ≤ (916089353535013763613061639041876220752569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185763924295940733486460924053518637257707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916089353535013763613061639041876220752569 : Int) - (Nat.log2 390626034077275139338180998268027506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G001082P05LogDown_exact : rdn (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK) = q11EdgeS000G001082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogArgument = N3.frac (916089353535013763613061639041876220752569) (390626034077275139338180998268027506250000) := rfl
  have hInt10 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781252068154550278676361996536055012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916089353535013763613061639041876220752569 : Int) * 1 * (781252068154550278676361996536055012500000 : Int) = (916089353535013763613061639041876220752569 : Int) * 390626034077275139338180998268027506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK) = N3.frac (916089353535013763613061639041876220752569) (781252068154550278676361996536055012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781252068154550278676361996536055012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289277734230 : Int) * 781252068154550278676361996536055012500000 ≤ (916089353535013763613061639041876220752569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746402284286403404671761490129925048756544 rfl
  have hInt18 : (916089353535013763613061639041876220752569 : Int) * 1099511627776 < ((1289277734230 : Int)+1) * 781252068154550278676361996536055012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34849783868146874004600506406129963743455 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK)) = N3.frac (1289277734230) 1099511627776 := root129_rdn_cert (1289277734230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P05LogDown = N3.frac (644638867115) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289277734230 : Int) * 549755813888 = (644638867115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK)) = q11EdgeS000G001082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P05LogUp_exact : rup (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK) = q11EdgeS000G001082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogArgument = N3.frac (916089353535013763613061639041876220752569) (390626034077275139338180998268027506250000) := rfl
  have hInt10 : (390626034077275139338180998268027506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781252068154550278676361996536055012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916089353535013763613061639041876220752569 : Int) * 1 * (781252068154550278676361996536055012500000 : Int) = (916089353535013763613061639041876220752569 : Int) * 390626034077275139338180998268027506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK) = N3.frac (916089353535013763613061639041876220752569) (781252068154550278676361996536055012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781252068154550278676361996536055012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289277734231 : Int)-1) * 781252068154550278676361996536055012500000 < (916089353535013763613061639041876220752569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746402284286403404671761490129925048756543 rfl
  have hInt18 : (916089353535013763613061639041876220752569 : Int) * 1099511627776 ≤ (1289277734231 : Int) * 781252068154550278676361996536055012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34849783868146874004600506406129963743456 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK)) = N3.frac (1289277734231) 1099511627776 := root129_rup_cert (1289277734231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P05LogUp = N3.frac (1289277734231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289277734231 : Int) * 1099511627776 = (1289277734231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P05LogArgument / pow2z q11EdgeS000G001082P05LogK)) = q11EdgeS000G001082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P05LogY_exact : logCoordinate q11EdgeS000G001082P05LogDown = q11EdgeS000G001082P05LogY := by
  have hBridge1 : q11EdgeS000G001082P05LogDown = N3.frac (644638867115) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((644638867115 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94883053227 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P05LogDown - (1 : Rat)) = N3.frac (94883053227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((644638867115 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194394681003 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P05LogDown + (1 : Rat)) = N3.frac (1194394681003) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94883053227 : Int) * 549755813888 * (1194394681003 : Int) = (94883053227 : Int) * 549755813888 * (1194394681003 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P05LogDown - (1 : Rat)) / (q11EdgeS000G001082P05LogDown + (1 : Rat))) = N3.frac (94883053227) (1194394681003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P05LogDown = ((q11EdgeS000G001082P05LogDown - (1 : Rat)) / (q11EdgeS000G001082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P05LogDown = N3.frac (94883053227) (1194394681003) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt23 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94883053227 : Int) * 1194394681003 = (94883053227 : Int) * 1194394681003 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P05LogDown = q11EdgeS000G001082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P05LogH0 : Rat := ((2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468 : Rat) / 2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865)
def q11EdgeS000G001082P05LogH1 : Rat := ((1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321 : Rat) / 4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955)
def q11EdgeS000G001082P05LogH2 : Rat := ((224564327035466467831298730466244001279593061476264707281045678841531173728 : Rat) / 1117758274615882986121281395031797672951414425420993818078326926968061010665)
def q11EdgeS000G001082P05LogH3 : Rat := ((22496841223909063158525808807597579865184862389511 : Rat) / 156704752517545036216121104441182535463812405202237)
def q11EdgeS000G001082P05LogH4 : Rat := ((15773390338197938855967860 : Rat) / 141231286746817554779514891)
def q11EdgeS000G001082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P05LogP1 : Rat := ((9002793789677715113529 : Rat) / 1426578654008258129086009)
def q11EdgeS000G001082P05LogP2 : Rat := ((81050296019459635351039919917867625358833841 : Rat) / 2035126656072013457352222135599773187841719548081)
def q11EdgeS000G001082P05LogP3 : Rat := ((729679101655531638842934169292799008800036926113469264916362134889 : Rat) / 2903268245755540223691639987095578371302375130963620306696953057059898729)
def q11EdgeS000G001082P05LogP4 : Rat := ((6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281 : Rat) / 4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561)
def q11EdgeS000G001082P05LogP5 : Rat := ((59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649 : Rat) / 5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049)
def q11EdgeS000G001082P05LogP6 : Rat := ((532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321 : Rat) / 8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441)
theorem q11EdgeS000G001082P05LogH6_exact : hsum (q11EdgeS000G001082P05LogY ^ 2) 6 0 = q11EdgeS000G001082P05LogH6 := by
  have hBridge1 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt2 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge6 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge8 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P05LogH5_exact : hsum (q11EdgeS000G001082P05LogY ^ 2) 5 1 = q11EdgeS000G001082P05LogH5 := by
  have hBridge1 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt2 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge6 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge8 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9002793789677715113529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1426578654008258129086009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH6)) = q11EdgeS000G001082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 5 0 q11EdgeS000G001082P05LogH6 q11EdgeS000G001082P05LogH5 q11EdgeS000G001082P05LogH6_exact hBridge32
theorem q11EdgeS000G001082P05LogH4_exact : hsum (q11EdgeS000G001082P05LogY ^ 2) 4 2 = q11EdgeS000G001082P05LogH4 := by
  have hBridge1 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt2 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge6 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge8 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogH4 = N3.frac (15773390338197938855967860) (141231286746817554779514891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15692365194090839419946099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9002793789677715113529 : Int) * (1 : Int) * (15692365194090839419946099 : Int) = (9002793789677715113529 : Int) * 1426578654008258129086009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH5) = N3.frac (9002793789677715113529) (15692365194090839419946099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15692365194090839419946099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141231286746817554779514891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15692365194090839419946099 + (9002793789677715113529 : Int) * 9) * (141231286746817554779514891 : Int) = (15773390338197938855967860 : Int) * 9 * 15692365194090839419946099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH5)) = N3.frac (15773390338197938855967860) (141231286746817554779514891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141231286746817554779514891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141231286746817554779514891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15773390338197938855967860 : Int) * 141231286746817554779514891 = (15773390338197938855967860 : Int) * 141231286746817554779514891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH5)) = q11EdgeS000G001082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 4 1 q11EdgeS000G001082P05LogH5 q11EdgeS000G001082P05LogH4 q11EdgeS000G001082P05LogH5_exact hBridge32
theorem q11EdgeS000G001082P05LogH3_exact : hsum (q11EdgeS000G001082P05LogY ^ 2) 3 3 = q11EdgeS000G001082P05LogH3 := by
  have hBridge1 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt2 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge6 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge8 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogH3 = N3.frac (22496841223909063158525808807597579865184862389511) (156704752517545036216121104441182535463812405202237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P05LogH4 = N3.frac (15773390338197938855967860) (141231286746817554779514891) := rfl
  have hInt19 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141231286746817554779514891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22386393216792148030874443491597505066258915028891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9002793789677715113529 : Int) * (15773390338197938855967860 : Int) * (22386393216792148030874443491597505066258915028891 : Int) = (15778286730987875378766473714296399846563908660 : Int) * 1426578654008258129086009 * 141231286746817554779514891 := rfl
  have hBridge23 : ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH4) = N3.frac (15778286730987875378766473714296399846563908660) (22386393216792148030874443491597505066258915028891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22386393216792148030874443491597505066258915028891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156704752517545036216121104441182535463812405202237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22386393216792148030874443491597505066258915028891 + (15778286730987875378766473714296399846563908660 : Int) * 7) * (156704752517545036216121104441182535463812405202237 : Int) = (22496841223909063158525808807597579865184862389511 : Int) * 7 * 22386393216792148030874443491597505066258915028891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH4)) = N3.frac (22496841223909063158525808807597579865184862389511) (156704752517545036216121104441182535463812405202237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156704752517545036216121104441182535463812405202237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156704752517545036216121104441182535463812405202237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22496841223909063158525808807597579865184862389511 : Int) * 156704752517545036216121104441182535463812405202237 = (22496841223909063158525808807597579865184862389511 : Int) * 156704752517545036216121104441182535463812405202237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH4)) = q11EdgeS000G001082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 3 2 q11EdgeS000G001082P05LogH4 q11EdgeS000G001082P05LogH3 q11EdgeS000G001082P05LogH4_exact hBridge32
theorem q11EdgeS000G001082P05LogH2_exact : hsum (q11EdgeS000G001082P05LogY ^ 2) 2 4 = q11EdgeS000G001082P05LogH2 := by
  have hBridge1 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt2 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge6 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge8 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogH2 = N3.frac (224564327035466467831298730466244001279593061476264707281045678841531173728) (1117758274615882986121281395031797672951414425420993818078326926968061010665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P05LogH3 = N3.frac (22496841223909063158525808807597579865184862389511) (156704752517545036216121104441182535463812405202237) := rfl
  have hInt19 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156704752517545036216121104441182535463812405202237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223551654923176597224256279006359534590282885084198763615665385393612202133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9002793789677715113529 : Int) * (22496841223909063158525808807597579865184862389511 : Int) * (223551654923176597224256279006359534590282885084198763615665385393612202133 : Int) = (202534422457974121408490291976893337862035278413188733076058689583794319 : Int) * 1426578654008258129086009 * 156704752517545036216121104441182535463812405202237 := rfl
  have hBridge23 : ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH3) = N3.frac (202534422457974121408490291976893337862035278413188733076058689583794319) (223551654923176597224256279006359534590282885084198763615665385393612202133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223551654923176597224256279006359534590282885084198763615665385393612202133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1117758274615882986121281395031797672951414425420993818078326926968061010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223551654923176597224256279006359534590282885084198763615665385393612202133 + (202534422457974121408490291976893337862035278413188733076058689583794319 : Int) * 5) * (1117758274615882986121281395031797672951414425420993818078326926968061010665 : Int) = (224564327035466467831298730466244001279593061476264707281045678841531173728 : Int) * 5 * 223551654923176597224256279006359534590282885084198763615665385393612202133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH3)) = N3.frac (224564327035466467831298730466244001279593061476264707281045678841531173728) (1117758274615882986121281395031797672951414425420993818078326926968061010665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1117758274615882986121281395031797672951414425420993818078326926968061010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1117758274615882986121281395031797672951414425420993818078326926968061010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224564327035466467831298730466244001279593061476264707281045678841531173728 : Int) * 1117758274615882986121281395031797672951414425420993818078326926968061010665 = (224564327035466467831298730466244001279593061476264707281045678841531173728 : Int) * 1117758274615882986121281395031797672951414425420993818078326926968061010665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH3)) = q11EdgeS000G001082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 2 3 q11EdgeS000G001082P05LogH3 q11EdgeS000G001082P05LogH2 q11EdgeS000G001082P05LogH3_exact hBridge32
theorem q11EdgeS000G001082P05LogH1_exact : hsum (q11EdgeS000G001082P05LogY ^ 2) 1 5 = q11EdgeS000G001082P05LogH1 := by
  have hBridge1 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt2 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge6 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge8 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogH1 = N3.frac (1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321) (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P05LogH2 = N3.frac (224564327035466467831298730466244001279593061476264707281045678841531173728) (1117758274615882986121281395031797672951414425420993818078326926968061010665) := rfl
  have hInt19 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1117758274615882986121281395031797672951414425420993818078326926968061010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1594570094908119309481130951869436442638138834203687221446966143619980390750529992277537905251285985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9002793789677715113529 : Int) * (224564327035466467831298730466244001279593061476264707281045678841531173728 : Int) * (1594570094908119309481130951869436442638138834203687221446966143619980390750529992277537905251285985 : Int) = (2021706328818052937700789151700847814415872590735425710559008527333655391234241547995264142166112 : Int) * 1426578654008258129086009 * 1117758274615882986121281395031797672951414425420993818078326926968061010665 := rfl
  have hBridge23 : ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH2) = N3.frac (2021706328818052937700789151700847814415872590735425710559008527333655391234241547995264142166112) (1594570094908119309481130951869436442638138834203687221446966143619980390750529992277537905251285985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1594570094908119309481130951869436442638138834203687221446966143619980390750529992277537905251285985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1594570094908119309481130951869436442638138834203687221446966143619980390750529992277537905251285985 + (2021706328818052937700789151700847814415872590735425710559008527333655391234241547995264142166112 : Int) * 3) * (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 : Int) = (1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321 : Int) * 3 * 1594570094908119309481130951869436442638138834203687221446966143619980390750529992277537905251285985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH2)) = N3.frac (1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321) (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321 : Int) * 4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 = (1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321 : Int) * 4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH2)) = q11EdgeS000G001082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 1 4 q11EdgeS000G001082P05LogH2 q11EdgeS000G001082P05LogH1 q11EdgeS000G001082P05LogH2_exact hBridge32
theorem q11EdgeS000G001082P05LogH0_exact : hsum (q11EdgeS000G001082P05LogY ^ 2) 0 6 = q11EdgeS000G001082P05LogH0 := by
  have hBridge1 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt2 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge6 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge8 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P05LogH0 = N3.frac (2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468) (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P05LogH1 = N3.frac (1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321) (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955) := rfl
  have hInt19 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9002793789677715113529 : Int) * (1600635213894573468294233319324538986081386451975893498578643169201981356924232716921523697677784321 : Int) * (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) = (4803396254396509065622196069344623625054635948968351378954618073499770667387258533043778863956518986845248581255897059603 : Int) * 1426578654008258129086009 * 4783710284724357928443392855608309327914416502611061664340898430859941172251589976832613715753857955 := rfl
  have hBridge23 : ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH1) = N3.frac (4803396254396509065622196069344623625054635948968351378954618073499770667387258533043778863956518986845248581255897059603) (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 + (4803396254396509065622196069344623625054635948968351378954618073499770667387258533043778863956518986845248581255897059603 : Int) * 1) * (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) = (2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468 : Int) * 1 * 2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH1)) = N3.frac (2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468) (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468 : Int) * 2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 = (2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468 : Int) * 2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P05LogY ^ 2) * q11EdgeS000G001082P05LogH1)) = q11EdgeS000G001082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 0 5 q11EdgeS000G001082P05LogH1 q11EdgeS000G001082P05LogH0 q11EdgeS000G001082P05LogH1_exact hBridge32
theorem q11EdgeS000G001082P05LogP0_exact : (q11EdgeS000G001082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P05LogP0 := by
  have hBridge1 : q11EdgeS000G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P05LogP1_exact : (q11EdgeS000G001082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P05LogP1 := by
  have hBridge1 : q11EdgeS000G001082P05LogP1 = N3.frac (9002793789677715113529) (1426578654008258129086009) := rfl
  have hBridge2 : q11EdgeS000G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt4 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge8 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge10 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9002793789677715113529 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1 * 1426578654008258129086009 := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogP0 * (q11EdgeS000G001082P05LogY ^ 2)) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9002793789677715113529 : Int) * 1426578654008258129086009 = (9002793789677715113529 : Int) * 1426578654008258129086009 := rfl
  have hBridge19 : (q11EdgeS000G001082P05LogP0 * (q11EdgeS000G001082P05LogY ^ 2)) = q11EdgeS000G001082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 0 q11EdgeS000G001082P05LogP0 q11EdgeS000G001082P05LogP1 q11EdgeS000G001082P05LogP0_exact hBridge19
theorem q11EdgeS000G001082P05LogP2_exact : (q11EdgeS000G001082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P05LogP2 := by
  have hBridge1 : q11EdgeS000G001082P05LogP2 = N3.frac (81050296019459635351039919917867625358833841) (2035126656072013457352222135599773187841719548081) := rfl
  have hBridge2 : q11EdgeS000G001082P05LogP1 = N3.frac (9002793789677715113529) (1426578654008258129086009) := rfl
  have hBridge3 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt4 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge8 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge10 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge9.trans hBridge8
  have hInt11 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2035126656072013457352222135599773187841719548081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9002793789677715113529 : Int) * (9002793789677715113529 : Int) * (2035126656072013457352222135599773187841719548081 : Int) = (81050296019459635351039919917867625358833841 : Int) * 1426578654008258129086009 * 1426578654008258129086009 := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogP1 * (q11EdgeS000G001082P05LogY ^ 2)) = N3.frac (81050296019459635351039919917867625358833841) (2035126656072013457352222135599773187841719548081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2035126656072013457352222135599773187841719548081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2035126656072013457352222135599773187841719548081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81050296019459635351039919917867625358833841 : Int) * 2035126656072013457352222135599773187841719548081 = (81050296019459635351039919917867625358833841 : Int) * 2035126656072013457352222135599773187841719548081 := rfl
  have hBridge19 : (q11EdgeS000G001082P05LogP1 * (q11EdgeS000G001082P05LogY ^ 2)) = q11EdgeS000G001082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 1 q11EdgeS000G001082P05LogP1 q11EdgeS000G001082P05LogP2 q11EdgeS000G001082P05LogP1_exact hBridge19
theorem q11EdgeS000G001082P05LogP3_exact : (q11EdgeS000G001082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P05LogP3 := by
  have hBridge1 : q11EdgeS000G001082P05LogP3 = N3.frac (729679101655531638842934169292799008800036926113469264916362134889) (2903268245755540223691639987095578371302375130963620306696953057059898729) := rfl
  have hBridge2 : q11EdgeS000G001082P05LogP2 = N3.frac (81050296019459635351039919917867625358833841) (2035126656072013457352222135599773187841719548081) := rfl
  have hBridge3 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt4 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge8 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge10 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge9.trans hBridge8
  have hInt11 : (2035126656072013457352222135599773187841719548081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2903268245755540223691639987095578371302375130963620306696953057059898729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81050296019459635351039919917867625358833841 : Int) * (9002793789677715113529 : Int) * (2903268245755540223691639987095578371302375130963620306696953057059898729 : Int) = (729679101655531638842934169292799008800036926113469264916362134889 : Int) * 2035126656072013457352222135599773187841719548081 * 1426578654008258129086009 := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogP2 * (q11EdgeS000G001082P05LogY ^ 2)) = N3.frac (729679101655531638842934169292799008800036926113469264916362134889) (2903268245755540223691639987095578371302375130963620306696953057059898729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2903268245755540223691639987095578371302375130963620306696953057059898729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2903268245755540223691639987095578371302375130963620306696953057059898729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (729679101655531638842934169292799008800036926113469264916362134889 : Int) * 2903268245755540223691639987095578371302375130963620306696953057059898729 = (729679101655531638842934169292799008800036926113469264916362134889 : Int) * 2903268245755540223691639987095578371302375130963620306696953057059898729 := rfl
  have hBridge19 : (q11EdgeS000G001082P05LogP2 * (q11EdgeS000G001082P05LogY ^ 2)) = q11EdgeS000G001082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 2 q11EdgeS000G001082P05LogP2 q11EdgeS000G001082P05LogP3 q11EdgeS000G001082P05LogP2_exact hBridge19
theorem q11EdgeS000G001082P05LogP4_exact : (q11EdgeS000G001082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P05LogP4 := by
  have hBridge1 : q11EdgeS000G001082P05LogP4 = N3.frac (6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281) (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561) := rfl
  have hBridge2 : q11EdgeS000G001082P05LogP3 = N3.frac (729679101655531638842934169292799008800036926113469264916362134889) (2903268245755540223691639987095578371302375130963620306696953057059898729) := rfl
  have hBridge3 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt4 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge8 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge10 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge9.trans hBridge8
  have hInt11 : (2903268245755540223691639987095578371302375130963620306696953057059898729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (729679101655531638842934169292799008800036926113469264916362134889 : Int) * (9002793789677715113529 : Int) * (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 : Int) = (6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281 : Int) * 2903268245755540223691639987095578371302375130963620306696953057059898729 * 1426578654008258129086009 := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogP3 * (q11EdgeS000G001082P05LogY ^ 2)) = N3.frac (6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281) (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281 : Int) * 4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 = (6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281 : Int) * 4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 := rfl
  have hBridge19 : (q11EdgeS000G001082P05LogP3 * (q11EdgeS000G001082P05LogY ^ 2)) = q11EdgeS000G001082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 3 q11EdgeS000G001082P05LogP3 q11EdgeS000G001082P05LogP4 q11EdgeS000G001082P05LogP3_exact hBridge19
theorem q11EdgeS000G001082P05LogP5_exact : (q11EdgeS000G001082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P05LogP5 := by
  have hBridge1 : q11EdgeS000G001082P05LogP5 = N3.frac (59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649) (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049) := rfl
  have hBridge2 : q11EdgeS000G001082P05LogP4 = N3.frac (6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281) (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561) := rfl
  have hBridge3 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt4 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge8 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge10 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge9.trans hBridge8
  have hInt11 : (4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6569150484842034410886376242314375995592071367276088702871802640062313945356975446813281 : Int) * (9002793789677715113529 : Int) * (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 : Int) = (59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649 : Int) * 4141740506254855349301638836024510240618542426503083692070041931480468547403974005915682870782561 * 1426578654008258129086009 := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogP4 * (q11EdgeS000G001082P05LogY ^ 2)) = N3.frac (59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649) (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649 : Int) * 5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 = (59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649 : Int) * 5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 := rfl
  have hBridge19 : (q11EdgeS000G001082P05LogP4 * (q11EdgeS000G001082P05LogY ^ 2)) = q11EdgeS000G001082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 4 q11EdgeS000G001082P05LogP4 q11EdgeS000G001082P05LogP5 q11EdgeS000G001082P05LogP4_exact hBridge19
theorem q11EdgeS000G001082P05LogP6_exact : (q11EdgeS000G001082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P05LogP6 := by
  have hBridge1 : q11EdgeS000G001082P05LogP6 = N3.frac (532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321) (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441) := rfl
  have hBridge2 : q11EdgeS000G001082P05LogP5 = N3.frac (59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649) (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049) := rfl
  have hBridge3 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hInt4 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge8 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge10 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge9.trans hBridge8
  have hInt11 : (5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59140707188394218607075946763430208307106487224519382272673115981940640634770576959508148546880837234179978649 : Int) * (9002793789677715113529 : Int) * (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 : Int) = (532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321 : Int) * 5908518596664533152912836632243319377228201289619144124718026591922981456221723538339791159039008670597708687721506289049 * 1426578654008258129086009 := rfl
  have hBridge15 : (q11EdgeS000G001082P05LogP5 * (q11EdgeS000G001082P05LogY ^ 2)) = N3.frac (532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321) (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321 : Int) * 8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 = (532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321 : Int) * 8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 := rfl
  have hBridge19 : (q11EdgeS000G001082P05LogP5 * (q11EdgeS000G001082P05LogY ^ 2)) = q11EdgeS000G001082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05LogY ^ 2) 5 q11EdgeS000G001082P05LogP5 q11EdgeS000G001082P05LogP6 q11EdgeS000G001082P05LogP5_exact hBridge19
def q11EdgeS000G001082P05LogPositive : QI := ⟨((937183293159 : Rat) / 1099511627776), ((117147911645 : Rat) / 137438953472)⟩
theorem q11EdgeS000G001082P05LogPositive_exact : logPos q11EdgeS000G001082P05LogArgument q11EdgeS000G001082P05LogK = q11EdgeS000G001082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P05LogArgument q11EdgeS000G001082P05LogK q11EdgeS000G001082P05LogDown q11EdgeS000G001082P05LogUp q11EdgeS000G001082P05LogY q11EdgeS000G001082P05LogH0 q11EdgeS000G001082P05LogP6 q11EdgeS000G001082P05LogPositive
    q11EdgeS000G001082P05LogDown_exact q11EdgeS000G001082P05LogUp_exact q11EdgeS000G001082P05LogY_exact q11EdgeS000G001082P05LogH0_exact q11EdgeS000G001082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P05LogDown = N3.frac (644638867115) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082P05LogUp = N3.frac (1289277734231) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P05LogY = N3.frac (94883053227) (1194394681003) := rfl
  have hBridge7 : q11EdgeS000G001082P05LogH0 = N3.frac (2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468) (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865) := rfl
  have hBridge8 : q11EdgeS000G001082P05LogP6 = N3.frac (532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321) (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (644638867115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644638867114 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1194394681003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194394681002 rfl
  have hInt15 : (0 : Int) * 1194394681003 ≤ (94883053227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94883053227 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G001082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94883053227 : Int) * (2279583055970241772937064299483022583857912132452338839395394855963847631312750820793863375093974857166963093354035818343468 : Int) * (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 : Int) = (216293800434991770269646320048969100407033347868564340138992654617099753189565608013172077014007482499572681612655550507147777211771236 : Int) * 1194394681003 * 2274779659715845263871442103413677960232857496503370488016440237890347860645363562260819596230018338180117844772779921283865 := rfl
  have hBridge21 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0) = N3.frac (216293800434991770269646320048969100407033347868564340138992654617099753189565608013172077014007482499572681612655550507147777211771236) (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (216293800434991770269646320048969100407033347868564340138992654617099753189565608013172077014007482499572681612655550507147777211771236 : Int) * (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 : Int) = (432587600869983540539292640097938200814066695737128680277985309234199506379131216026344154028014964999145363225311101014295554423542472 : Int) * 1 * 2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) = N3.frac (432587600869983540539292640097938200814066695737128680277985309234199506379131216026344154028014964999145363225311101014295554423542472) (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10067512762089229718344737777409052188161155069560796205323891404519371771301798283233088181850105054113815296510099749302605669596349832478060402819276767323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94883053227 : Int) * (532431591392823675245659499227605851185697751474829735121395774258877446505400653272538996421730073303445393274366665650325831042321 : Int) * (10067512762089229718344737777409052188161155069560796205323891404519371771301798283233088181850105054113815296510099749302605669596349832478060402819276767323 : Int) = (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867 : Int) * 1194394681003 * 8428966506812451904099111122629618320272196703293908603075912122812060676728149378959687223953089583829079382645553250881120601577516963735815441 := rfl
  have hBridge31 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) = N3.frac (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867) (10067512762089229718344737777409052188161155069560796205323891404519371771301798283233088181850105054113815296510099749302605669596349832478060402819276767323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1194394681003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94883053227 : Int) * (94883053227 : Int) * (1426578654008258129086009 : Int) = (9002793789677715113529 : Int) * 1194394681003 * 1194394681003 := rfl
  have hBridge36 : (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) = N3.frac (9002793789677715113529) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G001082P05LogY ^ 2) = (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogY) := pow_two q11EdgeS000G001082P05LogY
  have hBridge38 : (q11EdgeS000G001082P05LogY ^ 2) = N3.frac (9002793789677715113529) (1426578654008258129086009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1426578654008258129086009 - (9002793789677715113529 : Int) * 1) * (1426578654008258129086009 : Int) = (1417575860218580413972480 : Int) * 1 * 1426578654008258129086009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2)) = N3.frac (1417575860218580413972480) (1426578654008258129086009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10067512762089229718344737777409052188161155069560796205323891404519371771301798283233088181850105054113815296510099749302605669596349832478060402819276767323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1426578654008258129086009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10003979117367027539307225273523231895426218984549432128402632537559308517255227446737139301082834276589940073118534137146578495487926416392353206902519234560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1417575860218580413972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867 : Int) * 1426578654008258129086009 * (10003979117367027539307225273523231895426218984549432128402632537559308517255227446737139301082834276589940073118534137146578495487926416392353206902519234560 : Int) = (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867 : Int) * 10067512762089229718344737777409052188161155069560796205323891404519371771301798283233088181850105054113815296510099749302605669596349832478060402819276767323 * (1417575860218580413972480 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))) = N3.frac (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867) (10003979117367027539307225273523231895426218984549432128402632537559308517255227446737139301082834276589940073118534137146578495487926416392353206902519234560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10003979117367027539307225273523231895426218984549432128402632537559308517255227446737139301082834276589940073118534137146578495487926416392353206902519234560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867 : Int) * (5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 : Int) = (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867 : Int) * 1 * 10003979117367027539307225273523231895426218984549432128402632537559308517255227446737139301082834276589940073118534137146578495487926416392353206902519234560 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2)))) = N3.frac (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867) (5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G001082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G001082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G001082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G001082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1289277734231 : Int) * 549755813888 - (644638867115 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G001082P05LogUp - q11EdgeS000G001082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289277734230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (644638867115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1289277734230 : Int) = (1 : Int) * 1099511627776 * (644638867115 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G001082P05LogUp - q11EdgeS000G001082P05LogDown) / q11EdgeS000G001082P05LogDown) = N3.frac (1) (1289277734230) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((432587600869983540539292640097938200814066695737128680277985309234199506379131216026344154028014964999145363225311101014295554423542472 : Int) * 5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 - (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867 : Int) * 2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595) * (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 : Int) = (61322574042311994311738566633186764780209652839142541048253354366940480937000385074638135637904171458562378961163528747693043264495326162490450642331140187297 : Int) * 2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 * 5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) = N3.frac (61322574042311994311738566633186764780209652839142541048253354366940480937000385074638135637904171458562378961163528747693043264495326162490450642331140187297) (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G001082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((61322574042311994311738566633186764780209652839142541048253354366940480937000385074638135637904171458562378961163528747693043264495326162490450642331140187297 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560) * (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 : Int) = (31308214754703304303901966929167877431764182786103436668407010265348286877339207501465464154559726025642884727382837579087173706008227149751337278579325186113836947390650577 : Int) * 385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) + ((q11EdgeS000G001082P05LogK : Rat) * L2.lo)) = N3.frac (31308214754703304303901966929167877431764182786103436668407010265348286877339207501465464154559726025642884727382837579087173706008227149751337278579325186113836947390650577) (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (77030639203726112052665634606128885594781886181030627388700270539206675582865251339875972618337823929742538563012712856028654415257033406221119693149398106112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((432587600869983540539292640097938200814066695737128680277985309234199506379131216026344154028014964999145363225311101014295554423542472 : Int) * 5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 + (50518735025861603844159672565931091365829200814320487508285706555537945234041775327418889334916177084677420972539680151614378396681552332619867 : Int) * 2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595) * (77030639203726112052665634606128885594781886181030627388700270539206675582865251339875972618337823929742538563012712856028654415257033406221119693149398106112 : Int) = (12264514808463954839386509864035753073956961245442575749035751944403351387161987583640835614260918793503991210486913814104562875047734955352707920278072729363 : Int) * 2716984726018419893566239451908363224659295549135300381948720572154655466708222509657471351124484014443482028764332345099365386885916595 * 5001989558683513769653612636761615947713109492274716064201316268779654258627613723368569650541417138294970036559267068573289247743963208196176603451259617280 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) = N3.frac (12264514808463954839386509864035753073956961245442575749035751944403351387161987583640835614260918793503991210486913814104562875047734955352707920278072729363) (77030639203726112052665634606128885594781886181030627388700270539206675582865251339875972618337823929742538563012712856028654415257033406221119693149398106112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (77030639203726112052665634606128885594781886181030627388700270539206675582865251339875972618337823929742538563012712856028654415257033406221119693149398106112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289277734230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12264514808463954839386509864035753073956961245442575749035751944403351387161987583640835614260918793503991210486913814104562875047734955352707920278072729363 : Int) * 1289277734230 + (1 : Int) * 77030639203726112052665634606128885594781886181030627388700270539206675582865251339875972618337823929742538563012712856028654415257033406221119693149398106112) * (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 : Int) = (61322574042618509826807253543832213030729481679086178588402682313238672164134972247385859542108302988067452799107453472542821766303679838063492217288185781087 : Int) * 77030639203726112052665634606128885594781886181030627388700270539206675582865251339875972618337823929742538563012712856028654415257033406221119693149398106112 * 1289277734230 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) + ((q11EdgeS000G001082P05LogUp - q11EdgeS000G001082P05LogDown) / q11EdgeS000G001082P05LogDown)) = N3.frac (61322574042618509826807253543832213030729481679086178588402682313238672164134972247385859542108302988067452799107453472542821766303679838063492217288185781087) (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G001082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((61322574042618509826807253543832213030729481679086178588402682313238672164134972247385859542108302988067452799107453472542821766303679838063492217288185781087 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560) * (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 : Int) = (31308214754732535901368801961312812926261783056658387570213196691244296738720555970765138883155312591252287736896274263170968413747429385912873003889968454777348757547067183 : Int) * 385153196018630560263328173030644427973909430905153136943501352696033377914326256699379863091689119648712692815063564280143272076285167031105598465746990530560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) + ((q11EdgeS000G001082P05LogUp - q11EdgeS000G001082P05LogDown) / q11EdgeS000G001082P05LogDown)) + ((q11EdgeS000G001082P05LogK : Rat) * L2.hi)) = N3.frac (31308214754732535901368801961312812926261783056658387570213196691244296738720555970765138883155312591252287736896274263170968413747429385912873003889968454777348757547067183) (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937183293159 : Int) * 36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 ≤ (31308214754703304303901966929167877431764182786103436668407010265348286877339207501465464154559726025642884727382837579087173706008227149751337278579325186113836947390650577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350899864483291935875802305726383361937013412184505782246097698061072563958682153647848434534175964671330261294688920407538607748701379404555996891909662545091680903626752 rfl
  have hInt114 : (31308214754703304303901966929167877431764182786103436668407010265348286877339207501465464154559726025642884727382837579087173706008227149751337278579325186113836947390650577 : Int) * 1099511627776 < ((937183293159 : Int)+1) * 36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35380171227991698933963691734824270856155850710697682723260546808015108648879133769983806599692157619991363984526650141343185429067434697628067147805946337454908319096373247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) + ((q11EdgeS000G001082P05LogK : Rat) * L2.lo))) = N3.frac (937183293159) 1099511627776 := root129_rdn_cert (937183293159 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937183293160 : Int)-1) * 36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 < (31308214754732535901368801961312812926261783056658387570213196691244296738720555970765138883155312591252287736896274263170968413747429385912873003889968454777348757547067183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33491381177735876304415112615302348165589082312863681386083499688815647929530005739112247597246300366383312522179679209751974177378016795686739582767072064227003315160875007 rfl
  have hInt118 : (31308214754732535901368801961312812926261783056658387570213196691244296738720555970765138883155312591252287736896274263170968413747429385912873003889968454777348757547067183 : Int) * 1099511627776 ≤ (937183293160 : Int) * 36731071092474990869839494040550654218092864122882188505506644506076181212837815923631655034226333584662694245821339061750724036816136077032623144697856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3239689914739114565424381425248306052503781810018507119423144817260533283307810184519407436980033218279381723641659851998749859438119281345883561930783935772996684839124992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) + ((q11EdgeS000G001082P05LogUp - q11EdgeS000G001082P05LogDown) / q11EdgeS000G001082P05LogDown)) + ((q11EdgeS000G001082P05LogK : Rat) * L2.hi))) = N3.frac (937183293160) 1099511627776 := root129_rup_cert (937183293160 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G001082P05LogPositive.lo = N3.frac (937183293159) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G001082P05LogPositive.hi = N3.frac (117147911645) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937183293159 : Int) * 1099511627776 = (937183293159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) + ((q11EdgeS000G001082P05LogK : Rat) * L2.lo))) = q11EdgeS000G001082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937183293160 : Int) * 137438953472 = (117147911645 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082P05LogY * q11EdgeS000G001082P05LogP6) / ((1 : Rat) - (q11EdgeS000G001082P05LogY ^ 2))))) + ((q11EdgeS000G001082P05LogUp - q11EdgeS000G001082P05LogDown) / q11EdgeS000G001082P05LogDown)) + ((q11EdgeS000G001082P05LogK : Rat) * L2.hi))) = q11EdgeS000G001082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G001082P05LogValue : QI := ⟨((937183293159 : Rat) / 1099511627776), ((117147911645 : Rat) / 137438953472)⟩
theorem q11EdgeS000G001082P05LogValue_exact : logI q11EdgeS000G001082P05LogArgument = q11EdgeS000G001082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P05LogArgument q11EdgeS000G001082P05LogK q11EdgeS000G001082P05LogPositive q11EdgeS000G001082P05LogValue q11EdgeS000G001082P05LogK_exact q11EdgeS000G001082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P05LogArgument = N3.frac (916089353535013763613061639041876220752569) (390626034077275139338180998268027506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390626034077275139338180998268027506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390626034077275139338180998268027506249999 rfl
  have hInt7 : (0 : Int) * 390626034077275139338180998268027506250000 < (916089353535013763613061639041876220752569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916089353535013763613061639041876220752568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P05LogPositive.lo = N3.frac (937183293159) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082P05LogPositive.hi = N3.frac (117147911645) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G001082P05LogValue.lo = N3.frac (937183293159) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082P05LogValue.hi = N3.frac (117147911645) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937183293159 : Int) * 1099511627776 = (937183293159 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082P05LogPositive.lo = q11EdgeS000G001082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117147911645 : Int) * 137438953472 = (117147911645 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G001082P05LogPositive.hi = q11EdgeS000G001082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P05AtanMagnitude : Rat := ((957124151891743307413 : Rat) / 1646633087500000000)
def q11EdgeS000G001082P05AtanReduced : Rat := ((1646633087500000000 : Rat) / 957124151891743307413)
def q11EdgeS000G001082P05AtanRatio : Rat := ((1646633087500000000 : Rat) / 957124151891743307413)
def q11EdgeS000G001082P05AtanDown : Rat := ((1891596009 : Rat) / 1099511627776)
def q11EdgeS000G001082P05AtanUp : Rat := ((945798005 : Rat) / 549755813888)
def q11EdgeS000G001082P05AtanIndex : Nat := 0
theorem q11EdgeS000G001082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P05AtanArgument = q11EdgeS000G001082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P05AtanArgument = N3.frac (957124151891743307413) (1646633087500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt5 : (0 : Int) * 1646633087500000000 ≤ (957124151891743307413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957124151891743307413 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P05AtanMagnitude = N3.frac (957124151891743307413) (1646633087500000000) := rfl
  have hInt8 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957124151891743307413 : Int) * 1646633087500000000 = (957124151891743307413 : Int) * 1646633087500000000 := rfl
  have hBridge11 : q11EdgeS000G001082P05AtanArgument = q11EdgeS000G001082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P05AtanMagnitude = q11EdgeS000G001082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P05AtanMagnitude = N3.frac (957124151891743307413) (1646633087500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt5 : (1 : Int) * 1646633087500000000 < (957124151891743307413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955477518804243307412 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1646633087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1646633087500000000 * (957124151891743307413 : Int) = (1646633087500000000 : Int) * 1 * (957124151891743307413 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P05AtanMagnitude) = N3.frac (1646633087500000000) (957124151891743307413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P05AtanReduced = N3.frac (1646633087500000000) (957124151891743307413) := rfl
  have hInt14 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1646633087500000000 : Int) * 957124151891743307413 = (1646633087500000000 : Int) * 957124151891743307413 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P05AtanMagnitude) = q11EdgeS000G001082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P05AtanIndex_exact : atIdx q11EdgeS000G001082P05AtanReduced = q11EdgeS000G001082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P05AtanReduced = N3.frac (1646633087500000000) (957124151891743307413) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (957124151891743307413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957124151891743307412 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1646633087500000000 : Int) * 8 < (1 : Int) * 957124151891743307413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943951087191743307412 rfl
  have hBridge13 : q11EdgeS000G001082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P05AtanIndex]
theorem q11EdgeS000G001082P05AtanRatio_exact : (q11EdgeS000G001082P05AtanReduced - (q11EdgeS000G001082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P05AtanReduced * ((q11EdgeS000G001082P05AtanIndex : Rat) / 4)) = q11EdgeS000G001082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P05AtanReduced = N3.frac (1646633087500000000) (957124151891743307413) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1646633087500000000 : Int) * 1 - (0 : Int) * 957124151891743307413) * (957124151891743307413 : Int) = (1646633087500000000 : Int) * 957124151891743307413 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P05AtanReduced - ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1646633087500000000) (957124151891743307413) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1646633087500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 957124151891743307413 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P05AtanReduced * ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P05AtanReduced * ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1646633087500000000 : Int) * 1 * (957124151891743307413 : Int) = (1646633087500000000 : Int) * 957124151891743307413 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P05AtanReduced - ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P05AtanReduced * ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1646633087500000000) (957124151891743307413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P05AtanRatio = N3.frac (1646633087500000000) (957124151891743307413) := rfl
  have hInt35 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (957124151891743307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1646633087500000000 : Int) * 957124151891743307413 = (1646633087500000000 : Int) * 957124151891743307413 := rfl
  have hBridge38 : ((q11EdgeS000G001082P05AtanReduced - ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P05AtanReduced * ((q11EdgeS000G001082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P05AtanDown_exact : rdn q11EdgeS000G001082P05AtanRatio = q11EdgeS000G001082P05AtanDown := by
  have hBridge1 : q11EdgeS000G001082P05AtanRatio = N3.frac (1646633087500000000) (957124151891743307413) := rfl
  have hInt2 : 0 < (957124151891743307413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1891596009 : Int) * 957124151891743307413 ≤ (1646633087500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551014198045109085283 rfl
  have hInt4 : (1646633087500000000 : Int) * 1099511627776 < ((1891596009 : Int)+1) * 957124151891743307413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406109953846634222129 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P05AtanRatio) = N3.frac (1891596009) 1099511627776 := root129_rdn_cert (1891596009 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1891596009 : Int) * 1099511627776 = (1891596009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P05AtanRatio) = q11EdgeS000G001082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P05AtanUp_exact : rup q11EdgeS000G001082P05AtanRatio = q11EdgeS000G001082P05AtanUp := by
  have hBridge1 : q11EdgeS000G001082P05AtanRatio = N3.frac (1646633087500000000) (957124151891743307413) := rfl
  have hInt2 : 0 < (957124151891743307413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1891596010 : Int)-1) * 957124151891743307413 < (1646633087500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551014198045109085282 rfl
  have hInt4 : (1646633087500000000 : Int) * 1099511627776 ≤ (1891596010 : Int) * 957124151891743307413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406109953846634222130 rfl
  have hBridge5 : (rup q11EdgeS000G001082P05AtanRatio) = N3.frac (1891596010) 1099511627776 := root129_rup_cert (1891596010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P05AtanUp = N3.frac (945798005) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1891596010 : Int) * 549755813888 = (945798005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P05AtanRatio) = q11EdgeS000G001082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P05AtanH0 : Rat := ((994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G001082P05AtanH1 : Rat := ((822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G001082P05AtanH2 : Rat := ((136046936368801766070192807162292489673034655167402486785282668658748211277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G001082P05AtanH3 : Rat := ((16076481001959933415499378164888377959230706206695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G001082P05AtanH4 : Rat := ((13298151812541769539215207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G001082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P05AtanP1 : Rat := ((3578135461264728081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G001082P05AtanP2 : Rat := ((12803053379160148389367241638869942561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G001082P05AtanP3 : Rat := ((45811059308438133102022594134588728127868590523753755441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G001082P05AtanP4 : Rat := ((163918175829624094396284988979503553329106275822653249764891909895439238721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G001082P05AtanP5 : Rat := ((586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G001082P05AtanP6 : Rat := ((2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G001082P05AtanH6_exact : hsum (-q11EdgeS000G001082P05AtanDown ^ 2) 6 0 = q11EdgeS000G001082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge8 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (-3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P05AtanH5_exact : hsum (-q11EdgeS000G001082P05AtanDown ^ 2) 5 1 = q11EdgeS000G001082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge8 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (-3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3578135461264728081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH6)) = q11EdgeS000G001082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P05AtanDown ^ 2) 5 0 q11EdgeS000G001082P05AtanH6 q11EdgeS000G001082P05AtanH5 q11EdgeS000G001082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_37df639a87c282c5 : q11EdgeS000G001082P05AtanH4 = N3.frac (13298151812541769539215207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanH4_exact : hsum (-q11EdgeS000G001082P05AtanDown ^ 2) 4 2 = q11EdgeS000G001082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge8 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (-3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P05AtanH4 = N3.frac (13298151812541769539215207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37df639a87c282c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3578135461264728081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3578135461264728081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH5) = N3.frac (-3578135461264728081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3578135461264728081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298151812541769539215207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH5)) = N3.frac (13298151812541769539215207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298151812541769539215207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298151812541769539215207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH5)) = q11EdgeS000G001082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P05AtanDown ^ 2) 4 1 q11EdgeS000G001082P05AtanH5 q11EdgeS000G001082P05AtanH4 q11EdgeS000G001082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_faa2ea923be2971c : q11EdgeS000G001082P05AtanH3 = N3.frac (16076481001959933415499378164888377959230706206695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanH3_exact : hsum (-q11EdgeS000G001082P05AtanDown ^ 2) 3 3 = q11EdgeS000G001082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge8 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (-3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P05AtanH3 = N3.frac (16076481001959933415499378164888377959230706206695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_faa2ea923be2971c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P05AtanH4 = N3.frac (13298151812541769539215207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37df639a87c282c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3578135461264728081 : Int) * (13298151812541769539215207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5286954285526391593570712962179569221680863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH4) = N3.frac (-5286954285526391593570712962179569221680863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5286954285526391593570712962179569221680863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076481001959933415499378164888377959230706206695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH4)) = N3.frac (16076481001959933415499378164888377959230706206695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076481001959933415499378164888377959230706206695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076481001959933415499378164888377959230706206695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH4)) = q11EdgeS000G001082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P05AtanDown ^ 2) 3 2 q11EdgeS000G001082P05AtanH4 q11EdgeS000G001082P05AtanH3 q11EdgeS000G001082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7d9c1607f25a005 : q11EdgeS000G001082P05AtanH2 = N3.frac (136046936368801766070192807162292489673034655167402486785282668658748211277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanH2_exact : hsum (-q11EdgeS000G001082P05AtanDown ^ 2) 2 4 = q11EdgeS000G001082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge8 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (-3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P05AtanH2 = N3.frac (136046936368801766070192807162292489673034655167402486785282668658748211277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7d9c1607f25a005
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P05AtanH3 = N3.frac (16076481001959933415499378164888377959230706206695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_faa2ea923be2971c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3578135461264728081 : Int) * (16076481001959933415499378164888377959230706206695 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-57523826765461544220078982447209136320978404034598016201768156702295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH3) = N3.frac (-57523826765461544220078982447209136320978404034598016201768156702295) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-57523826765461544220078982447209136320978404034598016201768156702295 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046936368801766070192807162292489673034655167402486785282668658748211277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH3)) = N3.frac (136046936368801766070192807162292489673034655167402486785282668658748211277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046936368801766070192807162292489673034655167402486785282668658748211277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046936368801766070192807162292489673034655167402486785282668658748211277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH3)) = q11EdgeS000G001082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P05AtanDown ^ 2) 2 3 q11EdgeS000G001082P05AtanH3 q11EdgeS000G001082P05AtanH2 q11EdgeS000G001082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b6fe263cd0eb5e7 : q11EdgeS000G001082P05AtanH1 = N3.frac (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanH1_exact : hsum (-q11EdgeS000G001082P05AtanDown ^ 2) 1 5 = q11EdgeS000G001082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge8 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (-3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P05AtanH1 = N3.frac (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b6fe263cd0eb5e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P05AtanH2 = N3.frac (136046936368801766070192807162292489673034655167402486785282668658748211277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7d9c1607f25a005
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3578135461264728081 : Int) * (136046936368801766070192807162292489673034655167402486785282668658748211277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-486794367417635617646025498215706592493138341488244510934967003717876022557143051530542769437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH2) = N3.frac (-486794367417635617646025498215706592493138341488244510934967003717876022557143051530542769437) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-486794367417635617646025498215706592493138341488244510934967003717876022557143051530542769437 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH2)) = N3.frac (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH2)) = q11EdgeS000G001082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P05AtanDown ^ 2) 1 4 q11EdgeS000G001082P05AtanH2 q11EdgeS000G001082P05AtanH1 q11EdgeS000G001082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_099c0f10b102982f : q11EdgeS000G001082P05AtanH0 = N3.frac (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanH0_exact : hsum (-q11EdgeS000G001082P05AtanDown ^ 2) 0 6 = q11EdgeS000G001082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge8 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (-3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P05AtanH0 = N3.frac (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_099c0f10b102982f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P05AtanH1 = N3.frac (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b6fe263cd0eb5e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3578135461264728081 : Int) * (822353548446448128815230418798782917002263761692286851696078214110543440797478940329685811842273449 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-980830797797705861998213540932367643769415969913338837508808621096506813448601600914601847950934533009202371277007123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH1) = N3.frac (-980830797797705861998213540932367643769415969913338837508808621096506813448601600914601847950934533009202371277007123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-980830797797705861998213540932367643769415969913338837508808621096506813448601600914601847950934533009202371277007123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH1)) = N3.frac (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P05AtanDown ^ 2)) * q11EdgeS000G001082P05AtanH1)) = q11EdgeS000G001082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P05AtanDown ^ 2) 0 5 q11EdgeS000G001082P05AtanH1 q11EdgeS000G001082P05AtanH0 q11EdgeS000G001082P05AtanH1_exact hBridge33
theorem q11EdgeS000G001082P05AtanP0_exact : (q11EdgeS000G001082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d9d0e78032f9146 : q11EdgeS000G001082P05AtanP1 = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanP1_exact : (q11EdgeS000G001082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P05AtanP1 = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d9d0e78032f9146
  have hBridge2 : q11EdgeS000G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge10 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3578135461264728081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05AtanP0 * (q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3578135461264728081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3578135461264728081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P05AtanP0 * (q11EdgeS000G001082P05AtanDown ^ 2)) = q11EdgeS000G001082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05AtanDown ^ 2) 0 q11EdgeS000G001082P05AtanP0 q11EdgeS000G001082P05AtanP1 q11EdgeS000G001082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fed775a7db46d8a6 : q11EdgeS000G001082P05AtanP2 = N3.frac (12803053379160148389367241638869942561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanP2_exact : (q11EdgeS000G001082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P05AtanP2 = N3.frac (12803053379160148389367241638869942561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fed775a7db46d8a6
  have hBridge2 : q11EdgeS000G001082P05AtanP1 = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d9d0e78032f9146
  have hBridge3 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge10 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3578135461264728081 : Int) * (3578135461264728081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12803053379160148389367241638869942561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05AtanP1 * (q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (12803053379160148389367241638869942561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12803053379160148389367241638869942561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12803053379160148389367241638869942561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P05AtanP1 * (q11EdgeS000G001082P05AtanDown ^ 2)) = q11EdgeS000G001082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05AtanDown ^ 2) 1 q11EdgeS000G001082P05AtanP1 q11EdgeS000G001082P05AtanP2 q11EdgeS000G001082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a8daf709961e3e4 : q11EdgeS000G001082P05AtanP3 = N3.frac (45811059308438133102022594134588728127868590523753755441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanP3_exact : (q11EdgeS000G001082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P05AtanP3 = N3.frac (45811059308438133102022594134588728127868590523753755441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a8daf709961e3e4
  have hBridge2 : q11EdgeS000G001082P05AtanP2 = N3.frac (12803053379160148389367241638869942561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fed775a7db46d8a6
  have hBridge3 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge10 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12803053379160148389367241638869942561 : Int) * (3578135461264728081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (45811059308438133102022594134588728127868590523753755441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05AtanP2 * (q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (45811059308438133102022594134588728127868590523753755441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45811059308438133102022594134588728127868590523753755441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (45811059308438133102022594134588728127868590523753755441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P05AtanP2 * (q11EdgeS000G001082P05AtanDown ^ 2)) = q11EdgeS000G001082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05AtanDown ^ 2) 2 q11EdgeS000G001082P05AtanP2 q11EdgeS000G001082P05AtanP3 q11EdgeS000G001082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f6501bd6a457336 : q11EdgeS000G001082P05AtanP4 = N3.frac (163918175829624094396284988979503553329106275822653249764891909895439238721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanP4_exact : (q11EdgeS000G001082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P05AtanP4 = N3.frac (163918175829624094396284988979503553329106275822653249764891909895439238721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f6501bd6a457336
  have hBridge2 : q11EdgeS000G001082P05AtanP3 = N3.frac (45811059308438133102022594134588728127868590523753755441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a8daf709961e3e4
  have hBridge3 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge10 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45811059308438133102022594134588728127868590523753755441 : Int) * (3578135461264728081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (163918175829624094396284988979503553329106275822653249764891909895439238721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05AtanP3 * (q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (163918175829624094396284988979503553329106275822653249764891909895439238721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163918175829624094396284988979503553329106275822653249764891909895439238721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (163918175829624094396284988979503553329106275822653249764891909895439238721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P05AtanP3 * (q11EdgeS000G001082P05AtanDown ^ 2)) = q11EdgeS000G001082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05AtanDown ^ 2) 3 q11EdgeS000G001082P05AtanP3 q11EdgeS000G001082P05AtanP4 q11EdgeS000G001082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1ccaf3452cf4ea88 : q11EdgeS000G001082P05AtanP5 = N3.frac (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanP5_exact : (q11EdgeS000G001082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P05AtanP5 = N3.frac (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ccaf3452cf4ea88
  have hBridge2 : q11EdgeS000G001082P05AtanP4 = N3.frac (163918175829624094396284988979503553329106275822653249764891909895439238721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f6501bd6a457336
  have hBridge3 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge10 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163918175829624094396284988979503553329106275822653249764891909895439238721 : Int) * (3578135461264728081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05AtanP4 * (q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P05AtanP4 * (q11EdgeS000G001082P05AtanDown ^ 2)) = q11EdgeS000G001082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05AtanDown ^ 2) 4 q11EdgeS000G001082P05AtanP4 q11EdgeS000G001082P05AtanP5 q11EdgeS000G001082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b31e06126cb7af11 : q11EdgeS000G001082P05AtanP6 = N3.frac (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanP6_exact : (q11EdgeS000G001082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P05AtanP6 = N3.frac (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b31e06126cb7af11
  have hBridge2 : q11EdgeS000G001082P05AtanP5 = N3.frac (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ccaf3452cf4ea88
  have hBridge3 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1891596009 : Int) * (1891596009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3578135461264728081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P05AtanDown ^ 2) = (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanDown) := pow_two q11EdgeS000G001082P05AtanDown
  have hBridge10 : (q11EdgeS000G001082P05AtanDown ^ 2) = N3.frac (3578135461264728081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (586521437681804810587755675190447245004029892964178005934237346767561478717498925699711224401 : Int) * (3578135461264728081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P05AtanP5 * (q11EdgeS000G001082P05AtanDown ^ 2)) = N3.frac (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P05AtanP5 * (q11EdgeS000G001082P05AtanDown ^ 2)) = q11EdgeS000G001082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P05AtanDown ^ 2) 5 q11EdgeS000G001082P05AtanP5 q11EdgeS000G001082P05AtanP6 q11EdgeS000G001082P05AtanP5_exact hBridge19
def q11EdgeS000G001082P05AtanSeries : QI := ⟨((29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Rat) / (5005 * 2 ^ 520)), ((29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G001082P05AtanShifted : QI := ⟨((29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Rat) / (5005 * 2 ^ 520)), ((29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G001082P05AtanPositive : QI := ⟨((514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G001082P05AtanValue : QI := ⟨((1725217232035 : Rat) / 1099511627776), ((1725217232037 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b33f8c2af5b3f4dc : q11EdgeS000G001082P05AtanSeries.lo = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da4ee2a1af164beb : q11EdgeS000G001082P05AtanSeries.hi = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanSeries_exact : atser q11EdgeS000G001082P05AtanRatio = q11EdgeS000G001082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P05AtanRatio q11EdgeS000G001082P05AtanDown q11EdgeS000G001082P05AtanUp q11EdgeS000G001082P05AtanH0 q11EdgeS000G001082P05AtanP6 q11EdgeS000G001082P05AtanSeries
    q11EdgeS000G001082P05AtanDown_exact q11EdgeS000G001082P05AtanUp_exact q11EdgeS000G001082P05AtanH0_exact q11EdgeS000G001082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P05AtanDown = N3.frac (1891596009) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082P05AtanUp = N3.frac (945798005) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G001082P05AtanH0 = N3.frac (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_099c0f10b102982f
  have hBridge7 : q11EdgeS000G001082P05AtanP6 = N3.frac (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b31e06126cb7af11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1891596009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1891596009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1891596009 : Int) * (994165222232662009311666883007618639249292960823281139100966343459528237969670411330812546411005114168289712007136507942637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (1880558966661901526259869913034681334597973320765111957008361783331366867966230813118753391518184547639326173588458797942488950135733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanH0) = N3.frac (1880558966661901526259869913034681334597973320765111957008361783331366867966230813118753391518184547639326173588458797942488950135733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1891596009 : Int) * (2098653154961236121907302109926402257788700856620813396580605329712942716504987810585946801208992718550837104481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3969803932199932797906490139094061794561695705678811847305607288489131558186453371098024920653247001320823730445375616329 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanP6) = N3.frac (3969803932199932797906490139094061794561695705678811847305607288489131558186453371098024920653247001320823730445375616329) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3969803932199932797906490139094061794561695705678811847305607288489131558186453371098024920653247001320823730445375616329 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3969803932199932797906490139094061794561695705678811847305607288489131558186453371098024920653247001320823730445375616329 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanP6) / (13 : Rat)) = N3.frac (3969803932199932797906490139094061794561695705678811847305607288489131558186453371098024920653247001320823730445375616329) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1880558966661901526259869913034681334597973320765111957008361783331366867966230813118753391518184547639326173588458797942488950135733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3969803932199932797906490139094061794561695705678811847305607288489131558186453371098024920653247001320823730445375616329 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanH0) - ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanP6) / (13 : Rat))) = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1880558966661901526259869913034681334597973320765111957008361783331366867966230813118753391518184547639326173588458797942488950135733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3969803932199932797906490139094061794561695705678811847305607288489131558186453371098024920653247001320823730445375616329 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (29554931771369932257157969994382258970854419950750130198928479648058599015792876939259901598835575898844968948511162681333571057078449544275929122302326317769 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanH0) + ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanP6) / (13 : Rat))) = N3.frac (29554931771369932257157969994382258970854419950750130198928479648058599015792876939259901598835575898844968948511162681333571057078449544275929122302326317769) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((945798005 : Int) * 1099511627776 - (1891596009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G001082P05AtanUp - q11EdgeS000G001082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((29554931771369932257157969994382258970854419950750130198928479648058599015792876939259901598835575898844968948511162681333571057078449544275929122302326317769 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanH0) + ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P05AtanUp - q11EdgeS000G001082P05AtanDown)) = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P05AtanSeries.lo = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b33f8c2af5b3f4dc
  have hBridge52 : q11EdgeS000G001082P05AtanSeries.hi = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da4ee2a1af164beb
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanH0) - ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanP6) / (13 : Rat))) = q11EdgeS000G001082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanH0) + ((q11EdgeS000G001082P05AtanDown * q11EdgeS000G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P05AtanUp - q11EdgeS000G001082P05AtanDown)) = q11EdgeS000G001082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a93ef6d802fd6578 : q11EdgeS000G001082P05AtanShifted.lo = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7dfe2c1e6a66cc3 : q11EdgeS000G001082P05AtanShifted.hi = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanShifted_exact : atanS q11EdgeS000G001082P05AtanReduced = q11EdgeS000G001082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P05AtanReduced q11EdgeS000G001082P05AtanRatio q11EdgeS000G001082P05AtanIndex q11EdgeS000G001082P05AtanSeries q11EdgeS000G001082P05AtanShifted
    q11EdgeS000G001082P05AtanIndex_exact q11EdgeS000G001082P05AtanRatio_exact q11EdgeS000G001082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P05AtanSeries.lo = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b33f8c2af5b3f4dc
  have hBridge5 : q11EdgeS000G001082P05AtanSeries.hi = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da4ee2a1af164beb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P05AtanSeries.lo) = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P05AtanSeries.hi) = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P05AtanShifted.lo = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93ef6d802fd6578
  have hBridge17 : q11EdgeS000G001082P05AtanShifted.hi = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7dfe2c1e6a66cc3
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P05AtanSeries.lo) = q11EdgeS000G001082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P05AtanSeries.hi) = q11EdgeS000G001082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_05a60c5126845316 : q11EdgeS000G001082P05AtanPositive.lo = N3.frac (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49f31b7cba8f0ba7 : q11EdgeS000G001082P05AtanPositive.hi = N3.frac (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P05AtanPositive_exact : atanP q11EdgeS000G001082P05AtanMagnitude = q11EdgeS000G001082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P05AtanMagnitude q11EdgeS000G001082P05AtanReduced q11EdgeS000G001082P05AtanShifted q11EdgeS000G001082P05AtanPositive
    q11EdgeS000G001082P05AtanReduced_exact q11EdgeS000G001082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P05AtanMagnitude = N3.frac (957124151891743307413) (1646633087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt7 : (1 : Int) * 1646633087500000000 < (957124151891743307413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955477518804243307412 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P05AtanShifted.lo = N3.frac (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93ef6d802fd6578
  have hBridge24 : q11EdgeS000G001082P05AtanShifted.hi = N3.frac (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7dfe2c1e6a66cc3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (29554931786994283751489511112447153105969217311021863902966660258108679598717862492052828527537707944677746264166096471596211204670166662550766990260308648649 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P05AtanShifted.hi) = N3.frac (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (29554931771369932257157969994382255914105392156801875810931072545631017203287183566574779173517963762213669144942066935854382154078258527241656679363101744439 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P05AtanShifted.lo) = N3.frac (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P05AtanPositive.lo = N3.frac (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05a60c5126845316
  have hBridge46 : q11EdgeS000G001082P05AtanPositive.hi = N3.frac (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f31b7cba8f0ba7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P05AtanShifted.hi) = q11EdgeS000G001082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P05AtanShifted.lo) = q11EdgeS000G001082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P05AtanValue_exact : atanI q11EdgeS000G001082P05AtanArgument = q11EdgeS000G001082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P05AtanArgument q11EdgeS000G001082P05AtanMagnitude q11EdgeS000G001082P05AtanPositive q11EdgeS000G001082P05AtanValue
    q11EdgeS000G001082P05AtanMagnitude_exact q11EdgeS000G001082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P05AtanArgument = N3.frac (957124151891743307413) (1646633087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1646633087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646633087499999999 rfl
  have hInt7 : (0 : Int) * 1646633087500000000 ≤ (957124151891743307413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957124151891743307413 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P05AtanPositive.lo = N3.frac (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05a60c5126845316
  have hBridge10 : q11EdgeS000G001082P05AtanPositive.hi = N3.frac (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f31b7cba8f0ba7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1725217232035 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13504475006466521321619018644357790467255638591328446659773681606337881324181100658761144714816376641534919625640351481174794352012835794006735461658556408901416527748661248 rfl
  have hInt13 : (514133461711754251553577740816145698008598002258333929800480084879997431297885717685336516582501160141039608168279336706794397984519553537947412162675091762254815487184624923 : Int) * 1099511627776 < ((1725217232035 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314161924843937279866701270008084884669630230217582338767503784340085111695926822285054191527006629489268837455528411626847853028230292050631450150037981191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P05AtanPositive.lo) = N3.frac (1725217232035) 1099511627776 := root129_rdn_cert (1725217232035 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1725217232037 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13504476807831604656714914426370780306064470745730555824563182032479811277094366604621697266166303814078181636700403761883126676900010745175459981219127487319828135344603135 rfl
  have hInt17 : (514133461712052262409829024878349089107585102075661923588686555310476877162190811507024923687685389334434223429795916900407359737351543062245099677661962745567705206747013861 : Int) * 1099511627776 ≤ (1725217232037 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314161923042572196531605374226071894830821398063180229602714283913943181743013556339193638975656702316725575444468359346139520703343117099462725630477410112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G001082P05AtanPositive.hi) = N3.frac (1725217232037) 1099511627776 := root129_rup_cert (1725217232037 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P05AtanValue.lo = N3.frac (1725217232035) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P05AtanValue.hi = N3.frac (1725217232037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725217232035 : Int) * 1099511627776 = (1725217232035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P05AtanPositive.lo) = q11EdgeS000G001082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725217232037 : Int) * 1099511627776 = (1725217232037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P05AtanPositive.hi) = q11EdgeS000G001082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P05 : EV := ⟨⟨((-961643450571 : Rat) / 1099511627776), ((-961643450569 : Rat) / 1099511627776)⟩, ⟨((937183293159 : Rat) / 2199023255552), ((117147911645 : Rat) / 274877906944)⟩, ⟨((1725217232035 : Rat) / 1099511627776), ((1725217232037 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P05AtU_exact : edge q11EdgeS000G001082P05U q11EdgeS000G001082Y = q11EdgeS000G001082P05 := by
  refine q11Edge082_exact q11EdgeS000G001082P05U q11EdgeS000G001082Y q11EdgeS000G001082P05LogArgument q11EdgeS000G001082P05AtanArgument q11EdgeS000G001082P05LogValue q11EdgeS000G001082P05AtanValue q11EdgeS000G001082P05
    q11EdgeS000G001082P05LogArgument_exact q11EdgeS000G001082P05AtanArgument_exact q11EdgeS000G001082P05LogValue_exact q11EdgeS000G001082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P05U = N3.frac (957124151891743307413) (625000827261272622500) := rfl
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
  have hInt18 : (0 : Int) * 625000827261272622500 ≤ (957124151891743307413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957124151891743307413 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P05LogValue.lo = N3.frac (937183293159) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082P05LogValue.hi = N3.frac (117147911645) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937183293159 : Int) * (2199023255552 : Int) = (937183293159 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.lo) = N3.frac (937183293159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (117147911645 : Int) * (274877906944 : Int) = (117147911645 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.hi) = N3.frac (117147911645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P05AtanValue.lo = N3.frac (1725217232035) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P05AtanValue.hi = N3.frac (1725217232037) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937183293159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261839962393 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261839962393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (957124151891743307413 : Int) * (-1261839962393 : Int) * (1374391353886776914420558725120000 : Int) = (-1207737503828509394833229358119309 : Int) * 625000827261272622500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1207737503828509394833229358119309) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1725217232035 : Int) * (4294972980896177857564246016 : Int) = (17754998608712474737890625 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.lo) = N3.frac (17754998608712474737890625) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1207737503828509394833229358119309 : Int) * 4294972980896177857564246016 + (17754998608712474737890625 : Int) * 1374391353886776914420558725120000) * (1374391353886776914420558725120000 : Int) = (-1202055904273721402917104358119309 : Int) * 1374391353886776914420558725120000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.lo)) = N3.frac (-1202055904273721402917104358119309) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((117147911645 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157729995299 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157729995299) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625000827261272622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (957124151891743307413 : Int) * (-157729995299 : Int) * (171798919235847114302569840640000 : Int) = (-150967187978444033835167201851487 : Int) * 625000827261272622500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.hi) - (1 : Rat))) = N3.frac (-150967187978444033835167201851487) (171798919235847114302569840640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1725217232037 : Int) * (4294972980896177857564246016 : Int) = (17754998608733057651484375 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.hi) = N3.frac (17754998608733057651484375) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171798919235847114302569840640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-150967187978444033835167201851487 : Int) * 4294972980896177857564246016 + (17754998608733057651484375 : Int) * 171798919235847114302569840640000) * (171798919235847114302569840640000 : Int) = (-150256988034094711529107826851487 : Int) * 171798919235847114302569840640000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.hi)) = N3.frac (-150256988034094711529107826851487) (171798919235847114302569840640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374391353886776914420558725120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-961643450571 : Int) * 1374391353886776914420558725120000 ≤ (-1202055904273721402917104358119309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 877469650574693897912415437193216 rfl
  have hInt80 : (-1202055904273721402917104358119309 : Int) * 1099511627776 < ((-961643450571 : Int)+1) * 1374391353886776914420558725120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496921703312083016508143287926783 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.lo))) = N3.frac (-961643450571) 1099511627776 := root129_rdn_cert (-961643450571 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171798919235847114302569840640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-961643450569 : Int)-1) * 171798919235847114302569840640000 < (-150256988034094711529107826851487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70336174977959864964184788697087 rfl
  have hInt84 : (-150256988034094711529107826851487 : Int) * 1099511627776 ≤ (-961643450569 : Int) * 171798919235847114302569840640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101462744257887249338385051942912 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.hi))) = N3.frac (-961643450569) 1099511627776 := root129_rup_cert (-961643450569 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P05.g.lo = N3.frac (-961643450571) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-961643450571 : Int) * 1099511627776 = (-961643450571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.lo))) = q11EdgeS000G001082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P05.g.hi = N3.frac (-961643450569) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-961643450569 : Int) * 1099511627776 = (-961643450569 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P05AtanValue.hi))) = q11EdgeS000G001082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P05.l.lo = N3.frac (937183293159) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937183293159 : Int) * 2199023255552 = (937183293159 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.lo) = q11EdgeS000G001082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P05.l.hi = N3.frac (117147911645) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (117147911645 : Int) * 274877906944 = (117147911645 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P05LogValue.hi) = q11EdgeS000G001082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P05.a.lo = N3.frac (1725217232035) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725217232035 : Int) * 1099511627776 = (1725217232035 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P05AtanValue.lo = q11EdgeS000G001082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P05.a.hi = N3.frac (1725217232037) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725217232037 : Int) * 1099511627776 = (1725217232037 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P05AtanValue.hi = q11EdgeS000G001082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P05_exact : edge (q11EdgeS000G001082X - pinnedEdge 5) q11EdgeS000G001082Y = q11EdgeS000G001082P05 := by
  rw [q11EdgeS000G001082P05U_exact]
  exact q11EdgeS000G001082P05AtU_exact

end Li2Lean.P0.Q11Data
end
